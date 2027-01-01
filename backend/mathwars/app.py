"""FastAPI stateless server for MathWars (REST API + stateless `/mcp` + Flutter Web WASM bundle)."""

from __future__ import annotations

import asyncio
import hashlib
import hmac
import json
import mimetypes
import time
import uuid
from collections import defaultdict
from typing import Any

from fastapi import FastAPI, HTTPException, Request, Response
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, StreamingResponse
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel, Field

from .cas import evaluate_algebra_repl
from .config import Settings
from .fitch import (
    FitchScope,
    compute_proof_metrics,
    fitch_to_lean,
    lean_to_fitch,
)
from .gemini_service import GeminiService
from .lean_kernel import LeanKernelVerifier
from .mathjson import expr_to_mathjson
from .mcp_server import (
    AGENT_TOOL_DECLARATIONS,
    HOMOICONIC_OPS_SPEC,
    build_mcp_server,
    execute_agent_tool,
    execute_dag_step,
    get_mcp_catalog,
    render_mcp_prompt,
)
from .mcts import run_mcts_search
from .sheet import (
    Sheet,
    fitch_scope_to_sheet,
    lean_to_sheet,
    mark_sheet_kernel_verified,
    parse_homoiconic_fitch,
    sheet_to_fitch_scope,
    sheet_to_lean,
)
from .store import MathWarsStore

mimetypes.add_type("application/wasm", ".wasm")
mimetypes.add_type("text/javascript", ".mjs")

# --- Request models ---


class DagStepRequest(BaseModel):
    sequent_id: str
    parent_state_id: str | None = None
    op: str | list[Any]
    verify_kernel: bool = True


class DagMctsRequest(BaseModel):
    sequent_id: str
    root_state_id: str | None = None
    rollouts: int = 2


class SheetSyncRequest(BaseModel):
    theorem_name: str = ""
    theorem_signature: str = ""
    lean_body: str | None = None
    homoiconic_fitch: str | None = None
    sheet: dict[str, Any] | None = None
    fitch_tree: dict[str, Any] | None = None


class ProbeRowRequest(BaseModel):
    sequent_id: str
    sheet: dict[str, Any]
    focus_cell_id: str | None = None
    symbol_query: str = ""


class VerifyRequest(BaseModel):
    sequent_id: str
    state_id: str | None = None
    lean_body: str | None = None
    sheet: dict[str, Any] | None = None
    fitch_tree: dict[str, Any] | None = None
    allow_sorry: bool = True


class SubmitRequest(BaseModel):
    sequent_id: str
    state_id: str | None = None
    lean_body: str | None = None
    sheet: dict[str, Any] | None = None
    fitch_tree: dict[str, Any] | None = None
    author_label: str = ""
    commentary: str = ""
    channel: str = "web"


class AlgebraRequest(BaseModel):
    expression: str
    params: dict[str, float] = Field(default_factory=dict)
    x_min: float = -8.0
    x_max: float = 8.0
    samples: int = 240


class CompileStepRequest(BaseModel):
    sequent_id: str
    current_lean_body: str = ""
    step_request: str
    kernel_error: str = ""
    previous_interaction_id: str | None = None
    deep: bool = False


class AnnotateRequest(BaseModel):
    sequent_id: str
    lean_body: str


class GenerateSequentRequest(BaseModel):
    topic_prompt: str


class VoteRequest(BaseModel):
    axis: str  # "clear" | "clever"
    value: float = 1.0


class MemoryCreateRequest(BaseModel):
    title: str
    content: str
    formula: str = ""
    sequent_id: str = ""


class AgentChatRequest(BaseModel):
    sequent_id: str
    state_id: str | None = None
    message: str
    prompt_name: str | None = None
    previous_interaction_id: str | None = None
    deep: bool = False


_COOKIE_NAME = "mathwars_sid"


def _sign_sid(sid: str, secret: str) -> str:
    sig = hmac.new(secret.encode("utf-8"), sid.encode("utf-8"), hashlib.sha256).hexdigest()[:16]
    return f"{sid}.{sig}"


def _verify_sid(token: str, secret: str) -> str | None:
    if not token or "." not in token:
        return None
    sid, sig = token.rsplit(".", 1)
    expected = hmac.new(secret.encode("utf-8"), sid.encode("utf-8"), hashlib.sha256).hexdigest()[:16]
    return sid if hmac.compare_digest(sig, expected) else None


class _RateLimiter:
    def __init__(self, max_rpm: int) -> None:
        self.max_rpm = max(1, int(max_rpm))
        self._hits: dict[str, list[float]] = defaultdict(list)

    def check(self, key: str) -> None:
        now = time.monotonic()
        cutoff = now - 60.0
        bucket = [t for t in self._hits[key] if t > cutoff]
        if len(bucket) >= self.max_rpm:
            raise HTTPException(status_code=429, detail="Rate limit exceeded; please retry shortly.")
        bucket.append(now)
        self._hits[key] = bucket


def create_app(
    *,
    settings: Settings | None = None,
    store: MathWarsStore | None = None,
    verifier: LeanKernelVerifier | None = None,
    gemini: GeminiService | None = None,
) -> FastAPI:
    cfg = settings or Settings()
    mw_store = store or MathWarsStore(
        backend=cfg.storage,
        sqlite_path=cfg.sqlite_path,
        collection_prefix=cfg.firestore_prefix,
        embedding_dim=cfg.embedding_dim,
    )
    mw_verifier = verifier or LeanKernelVerifier(
        lean_env_dir=cfg.lean_env,
        timeout_s=cfg.lean_timeout_s,
    )
    if verifier is None:
        import threading as _threading

        _threading.Thread(
            target=mw_verifier.warmup,
            kwargs={"sequents": mw_store.list_sequents()},
            daemon=True,
        ).start()
    mw_gemini = gemini or GeminiService(cfg)
    limiter = _RateLimiter(cfg.rate_limit_rpm)

    mw_store.seed_curated_solutions(mw_gemini.embed_proof_style)

    app = FastAPI(title="MathWars API", version="0.2.0")
    app.add_middleware(
        CORSMiddleware,
        allow_origins=["*"],
        allow_credentials=True,
        allow_methods=["*"],
        allow_headers=["*"],
    )

    def get_or_issue_solver_id(request: Request, response: Response) -> str:
        hdr = (request.headers.get("X-MathWars-Solver") or "").strip()
        if 3 <= len(hdr) <= 64 and all(ch.isascii() and (ch.isalnum() or ch in "_.-") for ch in hdr):
            return hdr
        raw_cookie = request.cookies.get(_COOKIE_NAME, "")
        verified = _verify_sid(raw_cookie, cfg.session_secret)
        if verified:
            return verified
        new_sid = f"u_{uuid.uuid4().hex[:14]}"
        response.set_cookie(
            key=_COOKIE_NAME,
            value=_sign_sid(new_sid, cfg.session_secret),
            httponly=True,
            samesite="lax",
            max_age=60 * 60 * 24 * 30,
        )
        return new_sid

    def resolve_proof_inputs(
        *,
        theorem_name: str,
        theorem_signature: str,
        lean_body: str | None,
        sheet_dict: dict[str, Any] | None,
        fitch_tree_dict: dict[str, Any] | None,
    ) -> tuple[str, Sheet, FitchScope, dict[int, str]]:
        if sheet_dict is not None:
            sheet = Sheet.from_dict(sheet_dict)
            compiled = sheet_to_lean(sheet)
            scope = sheet_to_fitch_scope(sheet)
            return compiled.tactic_body, sheet, scope, compiled.line_to_fitch_id
        if fitch_tree_dict is not None:
            scope = FitchScope.from_dict(fitch_tree_dict)
            sheet = fitch_scope_to_sheet(scope, theorem_name=theorem_name, theorem_signature=theorem_signature)
            compiled = fitch_to_lean(scope)
            return compiled.tactic_body, sheet, scope, compiled.line_to_fitch_id
        body = lean_body or ""
        sheet = lean_to_sheet(body, theorem_name=theorem_name, theorem_signature=theorem_signature)
        scope = sheet_to_fitch_scope(sheet)
        compiled = sheet_to_lean(sheet)
        return body, sheet, scope, compiled.line_to_fitch_id

    # --- Health & Status ---

    @app.get("/api/health")
    def health() -> dict[str, Any]:
        return {
            "ok": True,
            "service": "mathwars",
            "ast_format": "MathJSON + lean-beam ProofState",
            "gemini_configured": mw_gemini.configured,
            "models": {
                "interactive": cfg.model_interactive,
                "deep": cfg.model_deep,
                "decision": cfg.model_decision,
                "embedding": cfg.model_embedding,
            },
            "lean_kernel": mw_verifier.status(),
            "storage": cfg.storage,
        }

    # --- Sequents ---

    @app.get("/api/sequents")
    def list_sequents(request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        return {"solver_id": sid, "sequents": mw_store.list_sequents(solver_id=sid)}

    @app.get("/api/sequents/{sequent_id}")
    def get_sequent(sequent_id: str, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        seq = mw_store.get_sequent(sequent_id, solver_id=sid)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {sequent_id!r}")
        return seq

    # --- Content-Addressed Proof-DAG Reducer & Online PUCT MCTS ---

    @app.get("/api/sequents/{sequent_id}/dag")
    def get_sequent_dag(sequent_id: str) -> dict[str, Any]:
        seq = mw_store.get_sequent(sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {sequent_id!r}")
        root = mw_store.ensure_root_proof_node(seq)
        nodes = mw_store.list_proof_nodes(sequent_id)
        return {
            "sequent_id": sequent_id,
            "root_state_id": root["state_id"],
            "nodes": nodes,
        }

    @app.get("/api/sequents/{sequent_id}/dag/stream")
    async def stream_sequent_dag(sequent_id: str, request: Request) -> StreamingResponse:
        seq = mw_store.get_sequent(sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {sequent_id!r}")
        root = mw_store.ensure_root_proof_node(seq)

        async def _events():
            last_fp = ""
            ticks = 0
            # Bound stream lifetime cleanly to 180s; EventSource reconnects automatically
            while ticks < 120:
                if await request.is_disconnected():
                    break
                nodes = await asyncio.to_thread(mw_store.list_proof_nodes, sequent_id)
                fp = f"{len(nodes)}:{nodes[-1]['state_id'] if nodes else ''}:{sum(int(n.get('visits', 0)) for n in nodes)}"
                if fp != last_fp:
                    last_fp = fp
                    payload = json.dumps(
                        {
                            "sequent_id": sequent_id,
                            "root_state_id": root["state_id"],
                            "nodes": nodes,
                        },
                        separators=(",", ":"),
                    )
                    yield f"id: {fp}\nevent: dag\ndata: {payload}\n\n"
                else:
                    yield ": keepalive\n\n"
                ticks += 1
                await asyncio.sleep(1.5)

        return StreamingResponse(
            _events(),
            media_type="text/event-stream",
            headers={
                "Cache-Control": "no-cache",
                "X-Accel-Buffering": "no",
            },
        )

    @app.get("/api/dag/{state_id}")
    def get_dag_node(state_id: str) -> dict[str, Any]:
        node = mw_store.get_proof_node(state_id)
        if node is None:
            raise HTTPException(status_code=404, detail=f"Unknown state_id {state_id!r}")
        return node

    @app.post("/api/dag/step")
    def dag_step(req: DagStepRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        seq = mw_store.get_sequent(req.sequent_id, solver_id=sid)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        try:
            node = execute_dag_step(
                store=mw_store,
                verifier=mw_verifier,
                sequent=seq,
                parent_state_id=req.parent_state_id,
                raw_op=req.op,
                verify_kernel=req.verify_kernel,
            )
            auto_solved = False
            solution_id: str | None = None
            ver_obj = node.get("verification") or {}
            has_open_hole = any(
                c.get("rule") in ("?", "hole", "open", "sorry") or c.get("tactic") in ("?", "sorry")
                for c in (node.get("sheet", {}).get("cells") or ())
                if c.get("role") in ("claim", "calc", "goal")
            )
            if req.verify_kernel and ver_obj.get("verified") and not has_open_hole:
                body = node.get("lean_body") or ""
                strict_ver = mw_verifier.verify(
                    theorem_name=seq["theorem_name"],
                    theorem_signature=seq["theorem_signature"],
                    tactic_body=body,
                    allow_sorry=False,
                )
                if strict_ver.verified:
                    sheet_obj = Sheet.from_dict(node["sheet"])
                    mark_sheet_kernel_verified(sheet_obj, full_verified=True)
                    scope_obj = sheet_to_fitch_scope(sheet_obj)
                    node = mw_store.upsert_proof_node(
                        {
                            **node,
                            "sheet": sheet_obj.to_dict(),
                            "verification": strict_ver.to_dict(),
                        }
                    )
                    metrics = compute_proof_metrics(body, scope_obj, list(strict_ver.axioms))
                    rubric = mw_gemini.score_proof_rubric(
                        theorem_signature=seq["theorem_signature"],
                        lean_body=body,
                    )
                    emb, emb_src = mw_gemini.embed_proof_style(
                        lean_body=body,
                        fitch_summary=scope_obj.title,
                        rubric=rubric,
                        channel="web",
                    )
                    sol = mw_store.record_verified_submission(
                        sequent_id=req.sequent_id,
                        theorem_signature=seq["theorem_signature"],
                        solver_id=sid,
                        author_label="",
                        lean_body=body,
                        sheet_dict=node["sheet"],
                        fitch_tree=scope_obj.to_dict(),
                        metrics=metrics,
                        embedding=emb,
                        embedding_source=emb_src,
                        rubric=rubric,
                        commentary="",
                        channel="web",
                    )
                    auto_solved = True
                    solution_id = sol["id"]
            return {
                "node": node,
                "nodes": mw_store.list_proof_nodes(req.sequent_id),
                "auto_solved": auto_solved,
                "solution_id": solution_id,
            }
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc))

    @app.post("/api/dag/mcts")
    def dag_mcts(req: DagMctsRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"mcts:{sid}")
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        rid = req.root_state_id or seq["root_state_id"]
        res = run_mcts_search(
            sequent=seq,
            root_state_id=rid,
            store=mw_store,
            verifier=mw_verifier,
            gemini=mw_gemini,
            rollouts=req.rollouts,
        )
        win_id = res.get("winning_state_id")
        if win_id:
            win_node = mw_store.get_proof_node(str(win_id))
            if win_node and (win_node.get("verification") or {}).get("verified"):
                win_cells = (win_node.get("sheet") or {}).get("cells") or ()
                if not any(c.get("hole_kind") in ("empty_hole", "error_hole") for c in win_cells):
                    body = str(win_node.get("lean_body") or "")
                    sheet_obj = Sheet.from_dict(win_node["sheet"])
                    scope_obj = sheet_to_fitch_scope(sheet_obj)
                    axioms = list((win_node.get("verification") or {}).get("axioms") or ())
                    metrics = compute_proof_metrics(body, scope_obj, axioms)
                    rubric = mw_gemini.score_proof_rubric(
                        theorem_signature=seq["theorem_signature"],
                        lean_body=body,
                    )
                    emb, emb_src = mw_gemini.embed_proof_style(
                        lean_body=body,
                        fitch_summary=scope_obj.title,
                        rubric=rubric,
                        channel="web",
                    )
                    mw_store.record_verified_submission(
                        sequent_id=req.sequent_id,
                        theorem_signature=seq["theorem_signature"],
                        solver_id=sid,
                        author_label="",
                        lean_body=body,
                        sheet_dict=win_node["sheet"],
                        fitch_tree=scope_obj.to_dict(),
                        metrics=metrics,
                        embedding=emb,
                        embedding_source=emb_src,
                        rubric=rubric,
                        commentary="",
                        channel="web",
                    )
        return res

    # --- Homoiconic Sheet <-> Fitch Text <-> Lean 4 Sync ---

    @app.post("/api/sheet/sync")
    def sheet_sync(req: SheetSyncRequest) -> dict[str, Any]:
        if req.sheet is not None:
            sheet = Sheet.from_dict(req.sheet)
        elif req.homoiconic_fitch is not None:
            sheet = parse_homoiconic_fitch(
                req.homoiconic_fitch,
                theorem_name=req.theorem_name,
                theorem_signature=req.theorem_signature,
            )
        elif req.fitch_tree is not None:
            scope = FitchScope.from_dict(req.fitch_tree)
            sheet = fitch_scope_to_sheet(
                scope,
                theorem_name=req.theorem_name,
                theorem_signature=req.theorem_signature,
            )
        else:
            sheet = lean_to_sheet(
                req.lean_body or "",
                theorem_name=req.theorem_name,
                theorem_signature=req.theorem_signature,
            )
        compiled = sheet_to_lean(sheet)
        scope = sheet_to_fitch_scope(sheet)
        return {
            "lean_body": compiled.tactic_body,
            "line_to_fitch_id": compiled.line_to_fitch_id,
            "sheet": sheet.to_dict(),
            "fitch_tree": scope.to_dict(),
        }

    # --- Symbolic Algebra & Witness Engine ---

    @app.post("/api/algebra/eval")
    def algebra_eval(req: AlgebraRequest) -> dict[str, Any]:
        try:
            return evaluate_algebra_repl(
                req.expression,
                params=req.params,
                x_min=req.x_min,
                x_max=req.x_max,
                samples=req.samples,
            )
        except Exception as exc:
            raise HTTPException(status_code=400, detail=str(exc))

    # --- Stateless In-Place Row Probe (`lean-beam` + direct `LEAN_PATH` `lean --json`) ---

    @app.get("/api/proof/symbols")
    def proof_symbols(q: str = "") -> dict[str, Any]:
        return {"symbols": mw_verifier.list_workspace_symbols(q)}

    @app.post("/api/proof/probe")
    def proof_probe(req: ProbeRowRequest, request: Request, response: Response) -> dict[str, Any]:
        get_or_issue_solver_id(request, response)
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        sheet = Sheet.from_dict(req.sheet)
        compiled = sheet_to_lean(sheet)
        focus_line: int | None = None
        if req.focus_cell_id:
            for ln_no, cid in compiled.line_to_fitch_id.items():
                if cid == req.focus_cell_id:
                    focus_line = ln_no
                    break
        ver = mw_verifier.probe_draft_sheet(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            tactic_body=compiled.tactic_body,
            line_to_fitch_id=compiled.line_to_fitch_id,
            focus_body_line=focus_line,
        )
        err_msgs = {d.fitch_line_id: d.message for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id}
        if ver.kernel_available or err_msgs:
            mark_sheet_kernel_verified(
                sheet,
                error_fitch_ids=set(err_msgs.keys()),
                error_messages=err_msgs,
                full_verified=ver.verified,
            )
        sheet_dict = sheet.to_dict()
        focus_cell = next(
            (c for c in sheet_dict["cells"] if c["id"] == req.focus_cell_id),
            None,
        )
        return {
            "lean_body": compiled.tactic_body,
            "sheet": sheet_dict,
            "focus_cell": focus_cell,
            "verification": ver.to_dict(),
            "symbols": mw_verifier.list_workspace_symbols(req.symbol_query) if req.symbol_query else [],
        }

    # --- Zero-Trust Lean 4 Verification & Submission ---

    @app.post("/api/proof/verify")
    def proof_verify(req: VerifyRequest, request: Request, response: Response) -> dict[str, Any]:
        get_or_issue_solver_id(request, response)
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        body, sheet, scope, line_map = resolve_proof_inputs(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            lean_body=req.lean_body,
            sheet_dict=req.sheet,
            fitch_tree_dict=req.fitch_tree,
        )
        ver = mw_verifier.verify(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            tactic_body=body,
            line_to_fitch_id=line_map,
            allow_sorry=req.allow_sorry,
        )
        err_msgs = {d.fitch_line_id: d.message for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id}
        full_ver = ver.verified
        if ver.kernel_available or err_msgs:
            mark_sheet_kernel_verified(
                sheet,
                error_fitch_ids=set(err_msgs.keys()),
                error_messages=err_msgs,
                full_verified=full_ver,
            )
        if req.state_id:
            existing_node = mw_store.get_proof_node(req.state_id)
            if existing_node is not None:
                mw_store.upsert_proof_node(
                    {
                        **existing_node,
                        "sheet": sheet.to_dict(),
                        "verification": ver.to_dict(),
                    }
                )
        return {
            "lean_body": body,
            "sheet": sheet.to_dict(),
            "fitch_tree": scope.to_dict(),
            "verification": ver.to_dict(),
        }

    @app.post("/api/proof/submit")
    def proof_submit(req: SubmitRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        body, sheet, scope, line_map = resolve_proof_inputs(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            lean_body=req.lean_body,
            sheet_dict=req.sheet,
            fitch_tree_dict=req.fitch_tree,
        )
        ver = mw_verifier.verify(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            tactic_body=body,
            line_to_fitch_id=line_map,
            allow_sorry=False,
        )
        err_msgs = {d.fitch_line_id: d.message for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id}
        if ver.kernel_available or err_msgs:
            mark_sheet_kernel_verified(
                sheet,
                error_fitch_ids=set(err_msgs.keys()),
                error_messages=err_msgs,
                full_verified=ver.verified,
            )
        if not ver.verified:
            return {
                "accepted": False,
                "lean_body": body,
                "sheet": sheet.to_dict(),
                "fitch_tree": scope.to_dict(),
                "verification": ver.to_dict(),
            }

        metrics = compute_proof_metrics(body, scope, list(ver.axioms))
        rubric = mw_gemini.score_proof_rubric(
            theorem_signature=seq["theorem_signature"],
            lean_body=body,
            commentary=req.commentary,
        )
        emb, emb_src = mw_gemini.embed_proof_style(
            lean_body=body,
            fitch_summary=scope.title,
            commentary=req.commentary,
            rubric=rubric,
            channel=req.channel,
        )
        sol = mw_store.record_verified_submission(
            sequent_id=req.sequent_id,
            theorem_signature=seq["theorem_signature"],
            solver_id=sid,
            author_label=req.author_label,
            lean_body=body,
            sheet_dict=sheet.to_dict(),
            fitch_tree=scope.to_dict(),
            metrics=metrics,
            embedding=emb,
            embedding_source=emb_src,
            rubric=rubric,
            commentary=req.commentary,
            channel=req.channel,
        )
        return {
            "accepted": True,
            "solution_id": sol["id"],
            "solver_count": sol["solver_count"],
            "lean_body": body,
            "sheet": sheet.to_dict(),
            "fitch_tree": scope.to_dict(),
            "metrics": metrics,
            "rubric": rubric,
            "verification": ver.to_dict(),
        }

    # --- Post-Solve Solutions (RACE + RM3 + MMR, Clear vs Clever) ---

    @app.get("/api/sequents/{sequent_id}/solutions")
    def get_solutions(
        sequent_id: str,
        request: Request,
        response: Response,
        axis: str = "balanced",
        mmr_lambda: float = 0.72,
    ) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        return mw_store.get_ranked_gallery(
            sequent_id=sequent_id,
            viewer_id=sid,
            axis=axis,
            mmr_lambda=mmr_lambda,
            require_solved=True,
        )

    @app.post("/api/solutions/{solution_id}/vote")
    def vote(solution_id: str, req: VoteRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        try:
            return mw_store.vote_solution(
                solution_id=solution_id,
                solver_id=sid,
                axis=req.axis,
                value=req.value,
            )
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc))
        except PermissionError as exc:
            raise HTTPException(status_code=403, detail=str(exc))
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc))

    # --- Runtime Gemini API Endpoints (Interactions API + Decisions API) ---

    @app.post("/api/ai/compile-step")
    def ai_compile_step(req: CompileStepRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"ai:{sid}")
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        try:
            compiled = mw_gemini.compile_fitch_step(
                theorem_signature=seq["theorem_signature"],
                current_lean_body=req.current_lean_body,
                step_request=req.step_request,
                kernel_error=req.kernel_error,
                previous_interaction_id=req.previous_interaction_id,
                deep=req.deep,
            )
            ver = mw_verifier.beam_branch_probe(
                theorem_name=seq["theorem_name"],
                theorem_signature=seq["theorem_signature"],
                prefix_tactic_body=req.current_lean_body,
                candidate_tactic=compiled["lean_tactic"],
            )
            compiled["kernel_probe"] = ver.to_dict()
            return compiled
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

    @app.post("/api/ai/annotate-proof")
    def ai_annotate_proof(req: AnnotateRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"ai:{sid}")
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")
        try:
            return mw_gemini.annotate_proof(
                theorem_signature=seq["theorem_signature"],
                lean_body=req.lean_body,
            )
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

    @app.post("/api/ai/generate-sequent")
    def ai_generate_sequent(req: GenerateSequentRequest, request: Request, response: Response) -> dict[str, Any]:
        """Sequent Studio: Gemini drafts a formal Sequent -> Lean 4 kernel verifies before publishing."""
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"ai:{sid}")
        try:
            draft = mw_gemini.generate_sequent(topic_prompt=req.topic_prompt)
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

        ver = mw_verifier.verify(
            theorem_name=draft["theorem_name"],
            theorem_signature=draft["theorem_signature"],
            tactic_body=draft["reference_solution"],
            allow_sorry=False,
        )
        published_sequent = None
        if ver.verified:
            seq_id = f"custom_{uuid.uuid4().hex[:8]}"
            fitch_starter = lean_to_fitch("  -- derive sequent", theorem_signature=draft["theorem_signature"])
            sheet_starter = lean_to_sheet(
                "  -- derive sequent",
                theorem_name=draft["theorem_name"],
                theorem_signature=draft["theorem_signature"],
            )
            canonical = f"theorem {draft['theorem_name']} {draft['theorem_signature']}"
            published_sequent = mw_store.save_sequent(
                {
                    "id": seq_id,
                    "theory": draft["theory"],
                    "tier": draft["tier"],
                    "title": draft["title"],
                    "polarity": draft["polarity"],
                    "prompt": draft["prompt"],
                    "theorem_name": draft["theorem_name"],
                    "theorem_signature": draft["theorem_signature"],
                    "signature_math_json": expr_to_mathjson(draft["theorem_signature"]),
                    "challenge_sha256": hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16],
                    "repl_expression": draft.get("repl_expression", ""),
                    "hints": [],
                    "starter_lean": "  -- write derivation here",
                    "starter_fitch": fitch_starter.to_dict(),
                    "starter_sheet": sheet_starter.to_dict(),
                    "solved": False,
                }
            )
        return {
            "draft": draft,
            "verification": ver.to_dict(),
            "published_sequent": published_sequent,
        }

    # --- Built-in MCP Catalog, Prompts, Persistent Solver Memory & Tool-Using Agent ---

    @app.get("/api/mcp/catalog")
    def api_mcp_catalog() -> dict[str, Any]:
        return get_mcp_catalog()

    @app.get("/api/mcp/prompts/{prompt_name}")
    def api_mcp_prompt(
        prompt_name: str,
        sequent_id: str,
        state_id: str = "",
        expression: str = "",
    ) -> dict[str, Any]:
        try:
            rendered = render_mcp_prompt(
                prompt_name=prompt_name,
                store=mw_store,
                sequent_id=sequent_id,
                state_id=state_id,
                expression=expression,
            )
            return {"prompt_name": prompt_name, "sequent_id": sequent_id, "rendered": rendered}
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc))

    @app.get("/api/memory")
    def api_list_memory(request: Request, response: Response, query: str = "") -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        return {"solver_id": sid, "memories": mw_store.list_solver_memories(sid, query=query)}

    @app.post("/api/memory")
    def api_create_memory(req: MemoryCreateRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        doc = mw_store.add_solver_memory(
            solver_id=sid,
            title=req.title,
            content=req.content,
            formula=req.formula,
            sequent_id=req.sequent_id,
        )
        return {"memory": doc, "memories": mw_store.list_solver_memories(sid)}

    @app.delete("/api/memory/{memory_id}")
    def api_delete_memory(memory_id: str, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        deleted = mw_store.delete_solver_memory(sid, memory_id)
        return {"deleted": deleted, "memories": mw_store.list_solver_memories(sid)}

    @app.post("/api/agent/chat")
    def api_agent_chat(req: AgentChatRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"agent:{sid}")
        seq = mw_store.get_sequent(req.sequent_id)
        if seq is None:
            raise HTTPException(status_code=404, detail=f"Unknown sequent {req.sequent_id!r}")

        active_sid = req.state_id or seq["root_state_id"]
        node = mw_store.get_proof_node(active_sid) or mw_store.ensure_root_proof_node(seq)
        user_msg = req.message.strip()
        if req.prompt_name:
            try:
                rendered_p = render_mcp_prompt(
                    prompt_name=req.prompt_name,
                    store=mw_store,
                    sequent_id=req.sequent_id,
                    state_id=node["state_id"],
                )
                user_msg = f"{rendered_p}\n\n{user_msg}".strip()
            except KeyError as exc:
                raise HTTPException(status_code=404, detail=str(exc))

        if not user_msg:
            raise HTTPException(status_code=400, detail="Empty message")

        # Direct homoiconic Level-2 `@op` execution works even offline without GEMINI_API_KEY
        if user_msg.startswith(("(@", "@", '["@')):
            out, new_sid = execute_agent_tool(
                tool_name="step_proof_dag",
                arguments={"op_sexpr": user_msg, "verify_kernel": True},
                store=mw_store,
                verifier=mw_verifier,
                gemini=mw_gemini,
                solver_id=sid,
                sequent_id=req.sequent_id,
                current_state_id=node["state_id"],
            )
            final_sid = new_sid or node["state_id"]
            return {
                "interaction_id": req.previous_interaction_id,
                "model": "dag-reducer",
                "reply": f"Applied `{user_msg}` -> Proof-DAG state `{final_sid[:8]}` ({out.get('lattice_summary')}).",
                "tool_traces": [
                    {
                        "tool": "step_proof_dag",
                        "arguments": {"op_sexpr": user_msg, "verify_kernel": True},
                        "result": out,
                        "is_error": False,
                    }
                ],
                "active_state_id": final_sid,
                "nodes": mw_store.list_proof_nodes(req.sequent_id),
                "memories": mw_store.list_solver_memories(sid),
            }

        memories = mw_store.list_solver_memories(sid, limit=10)
        mem_lines = "\n".join(
            f"- [{m['title']}] {m['content']}" + (f" (`{m['formula']}`)" if m.get("formula") else "") for m in memories
        )
        system_ctx = (
            "You are the MathWars formal verification assistant connected to MCP tools, "
            "exact rational domain witness evaluation, the Proof-DAG CRDT, and Lean 4.37.1 "
            "(Core + MathWarsLib, NO Mathlib, NO sorry; available tactics include intro, have, calc, "
            "omega, grind, simp, rw, induction, rcases, by_cases, exact).\n"
            f"{HOMOICONIC_OPS_SPEC}\n"
            f"Active Sequent: `{seq['title']}` (`theorem {seq['theorem_name']} {seq['theorem_signature']}`)\n"
            f"Active Proof-DAG State `{node['state_id']}`:\n```\n{node['sheet'].get('fitch_text', '')}\n```\n"
            f"Current Lean Body:\n```lean\n{node.get('lean_body', '')}\n```\n"
            + (f"Solver Persistent Memory:\n{mem_lines}\n" if mem_lines else "")
            + "Use MCP tools (`explore_algebra`, `step_proof_dag`, `check_proof`, `search_proof_mcts`, "
            "`save_memory`, `recall_memory`) to verify claims before stating them."
        )

        tracked_sid = node["state_id"]

        def _exec_tool(tname: str, targs: dict[str, Any]) -> dict[str, Any]:
            nonlocal tracked_sid
            res_dict, updated_sid = execute_agent_tool(
                tool_name=tname,
                arguments=targs,
                store=mw_store,
                verifier=mw_verifier,
                gemini=mw_gemini,
                solver_id=sid,
                sequent_id=req.sequent_id,
                current_state_id=tracked_sid,
            )
            if updated_sid:
                tracked_sid = updated_sid
            return res_dict

        try:
            turn = mw_gemini.run_agent_turn_with_tools(
                user_message=user_msg,
                system_context=system_ctx,
                tools=AGENT_TOOL_DECLARATIONS,
                tool_executor=_exec_tool,
                previous_interaction_id=req.previous_interaction_id,
                deep=req.deep,
            )
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

        return {
            **turn,
            "active_state_id": tracked_sid,
            "nodes": mw_store.list_proof_nodes(req.sequent_id),
            "memories": mw_store.list_solver_memories(sid),
        }

    # --- Mount Stateless Agent-Native MCP Server (Streamable HTTP at /mcp) ---
    try:
        mcp = build_mcp_server(store=mw_store, verifier=mw_verifier, gemini=mw_gemini)
        app.mount("/mcp", mcp.streamable_http_app(streamable_http_path="/", stateless_http=True))
    except Exception:
        pass

    # --- Serve compiled Flutter Web (--wasm) static bundle if present ---
    dist_dir = cfg.frontend_dist
    if dist_dir.is_dir() and (dist_dir / "index.html").is_file():

        @app.get("/")
        def serve_index() -> FileResponse:
            return FileResponse(dist_dir / "index.html", headers={"Cache-Control": "no-cache"})

        app.mount("/", StaticFiles(directory=str(dist_dir), html=True), name="flutter_web")

    return app

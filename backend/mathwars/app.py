"""FastAPI web server for MathWars (API + MCP + static Flutter Web WASM frontend)."""

from __future__ import annotations

import hashlib
import hmac
import re
import time
import uuid
from collections import defaultdict
from typing import Any

from fastapi import FastAPI, HTTPException, Request, Response
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel, Field

from .cas import evaluate_algebra_repl
from .config import Settings
from .fitch import (
    FitchScope,
    compute_proof_metrics,
    fitch_to_lean,
    lean_expr_to_latex,
    lean_to_fitch,
)
from .gemini_service import GeminiService
from .lean_kernel import LeanKernelVerifier
from .mcp_server import build_mcp_server
from .store import MathWarsStore

# --- Request models ---

class VerifyRequest(BaseModel):
    kata_id: str
    lean_body: str | None = None
    fitch_tree: dict[str, Any] | None = None
    allow_sorry: bool = True


class SubmitRequest(BaseModel):
    kata_id: str
    lean_body: str | None = None
    fitch_tree: dict[str, Any] | None = None
    author_label: str = ""
    commentary: str = ""
    channel: str = "web"


class FitchSyncRequest(BaseModel):
    theorem_signature: str = ""
    lean_body: str | None = None
    fitch_tree: dict[str, Any] | None = None


class AlgebraRequest(BaseModel):
    expression: str
    params: dict[str, float] = Field(default_factory=dict)
    x_min: float = -8.0
    x_max: float = 8.0
    samples: int = 240


class CompileStepRequest(BaseModel):
    kata_id: str
    current_lean_body: str = ""
    step_request: str
    kernel_error: str = ""
    previous_interaction_id: str | None = None
    deep: bool = False


class AnnotateRequest(BaseModel):
    kata_id: str
    lean_body: str


class GenerateKataRequest(BaseModel):
    topic_prompt: str


class VoteRequest(BaseModel):
    axis: str  # "best_practice" | "clever"
    value: float = 1.0


# --- Signed anonymous guest session cookie (zero login wall for judges!) ---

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
    cfg = settings or Settings.from_env()
    mw_store = store or MathWarsStore(
        backend=cfg.storage_backend,
        sqlite_path=cfg.sqlite_path,
        firestore_project=cfg.firestore_project,
        collection_prefix=cfg.firestore_collection_prefix,
        embedding_dim=cfg.embedding_dim,
    )
    mw_verifier = verifier or LeanKernelVerifier(
        lean_env_dir=cfg.lean_env_dir,
        timeout_s=cfg.lean_timeout_s,
        use_bwrap=cfg.lean_use_bwrap,
    )
    mw_gemini = gemini or GeminiService(cfg)
    limiter = _RateLimiter(cfg.max_requests_per_min)

    # Seed reference multi-style solutions cleanly on fresh storage
    mw_store.seed_curated_solutions(mw_gemini.embed_proof_style)

    app = FastAPI(title="MathWars API", version="0.1.0")
    app.add_middleware(
        CORSMiddleware,
        allow_origins=["*"],
        allow_credentials=True,
        allow_methods=["*"],
        allow_headers=["*"],
    )

    def get_or_issue_solver_id(request: Request, response: Response) -> str:
        # Allow explicit header for MCP/agent HTTP clients or signed cookie for browsers
        hdr = (request.headers.get("X-MathWars-Solver") or "").strip()
        if hdr and re.match(r"^[A-Za-z0-9_.-]{3,64}$", hdr):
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
        theorem_signature: str,
        lean_body: str | None,
        fitch_tree_dict: dict[str, Any] | None,
    ) -> tuple[str, FitchScope, dict[int, str]]:
        if fitch_tree_dict is not None:
            tree = FitchScope.from_dict(fitch_tree_dict)
            compiled = fitch_to_lean(tree)
            return compiled.tactic_body, tree, compiled.line_to_fitch_id
        body = lean_body or ""
        tree = lean_to_fitch(body, theorem_signature=theorem_signature)
        return body, tree, {}

    # --- Health & Status ---

    @app.get("/api/health")
    def health() -> dict[str, Any]:
        return {
            "ok": True,
            "service": "mathwars",
            "gemini_configured": mw_gemini.configured,
            "models": {
                "interactive": cfg.model_interactive,
                "deep": cfg.model_deep,
                "decision": cfg.model_decision,
                "embedding": cfg.model_embedding,
            },
            "lean_kernel": mw_verifier.status(),
            "storage": cfg.storage_backend,
        }

    # --- Katas ---

    @app.get("/api/katas")
    def list_katas(request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        return {"solver_id": sid, "katas": mw_store.list_katas(solver_id=sid)}

    @app.get("/api/katas/{kata_id}")
    def get_kata(kata_id: str, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        kata = mw_store.get_kata(kata_id, solver_id=sid)
        if kata is None:
            raise HTTPException(status_code=404, detail=f"Unknown kata {kata_id!r}")
        return kata

    # --- Bidirectional Fitch <-> Lean Sync ---

    @app.post("/api/fitch/sync")
    def fitch_sync(req: FitchSyncRequest) -> dict[str, Any]:
        if req.fitch_tree is not None:
            tree = FitchScope.from_dict(req.fitch_tree)
            compiled = fitch_to_lean(tree)
            return {
                "lean_body": compiled.tactic_body,
                "line_to_fitch_id": compiled.line_to_fitch_id,
                "fitch_tree": tree.to_dict(),
            }
        tree = lean_to_fitch(req.lean_body or "", theorem_signature=req.theorem_signature)
        return {
            "lean_body": req.lean_body or "",
            "fitch_tree": tree.to_dict(),
            "latex_preview": lean_expr_to_latex(req.theorem_signature),
        }

    # --- Applied Algebra & Exploration REPL ---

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

    # --- Zero-Trust Lean 4 Verification & Submission ---

    @app.post("/api/proof/verify")
    def proof_verify(req: VerifyRequest, request: Request, response: Response) -> dict[str, Any]:
        get_or_issue_solver_id(request, response)
        kata = mw_store.get_kata(req.kata_id)
        if kata is None:
            raise HTTPException(status_code=404, detail=f"Unknown kata {req.kata_id!r}")
        body, tree, line_map = resolve_proof_inputs(
            theorem_signature=kata["theorem_signature"],
            lean_body=req.lean_body,
            fitch_tree_dict=req.fitch_tree,
        )
        ver = mw_verifier.verify(
            theorem_name=kata["theorem_name"],
            theorem_signature=kata["theorem_signature"],
            tactic_body=body,
            line_to_fitch_id=line_map,
            allow_sorry=req.allow_sorry,
        )
        return {
            "lean_body": body,
            "fitch_tree": tree.to_dict(),
            "verification": ver.to_dict(),
        }

    @app.post("/api/proof/submit")
    def proof_submit(req: SubmitRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        kata = mw_store.get_kata(req.kata_id)
        if kata is None:
            raise HTTPException(status_code=404, detail=f"Unknown kata {req.kata_id!r}")
        body, tree, line_map = resolve_proof_inputs(
            theorem_signature=kata["theorem_signature"],
            lean_body=req.lean_body,
            fitch_tree_dict=req.fitch_tree,
        )
        ver = mw_verifier.verify(
            theorem_name=kata["theorem_name"],
            theorem_signature=kata["theorem_signature"],
            tactic_body=body,
            line_to_fitch_id=line_map,
            allow_sorry=False,
        )
        if not ver.verified:
            return {
                "accepted": False,
                "lean_body": body,
                "fitch_tree": tree.to_dict(),
                "verification": ver.to_dict(),
            }

        metrics = compute_proof_metrics(body, tree, list(ver.axioms))
        rubric = mw_gemini.score_proof_rubric(
            theorem_signature=kata["theorem_signature"],
            lean_body=body,
            commentary=req.commentary,
        )
        emb, emb_src = mw_gemini.embed_proof_style(
            lean_body=body,
            fitch_summary=tree.title,
            commentary=req.commentary,
            rubric=rubric,
            channel=req.channel,
        )
        sol = mw_store.record_verified_submission(
            kata_id=req.kata_id,
            theorem_signature=kata["theorem_signature"],
            solver_id=sid,
            author_label=req.author_label,
            lean_body=body,
            fitch_tree=tree.to_dict(),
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
            "fitch_tree": tree.to_dict(),
            "metrics": metrics,
            "rubric": rubric,
            "verification": ver.to_dict(),
        }

    # --- Post-Solve Solutions Gallery (RACE + RM3 + MMR) & Dual-Axis Voting ---

    @app.get("/api/katas/{kata_id}/solutions")
    def get_solutions(
        kata_id: str,
        request: Request,
        response: Response,
        axis: str = "balanced",
        mmr_lambda: float = 0.72,
    ) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        return mw_store.get_ranked_gallery(
            kata_id=kata_id,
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
        kata = mw_store.get_kata(req.kata_id)
        if kata is None:
            raise HTTPException(status_code=404, detail=f"Unknown kata {req.kata_id!r}")
        try:
            compiled = mw_gemini.compile_fitch_step(
                theorem_signature=kata["theorem_signature"],
                current_lean_body=req.current_lean_body,
                step_request=req.step_request,
                kernel_error=req.kernel_error,
                previous_interaction_id=req.previous_interaction_id,
                deep=req.deep,
            )
            # Zero-trust: immediately probe the candidate Lean tactic against our real Lean kernel!
            candidate_body = (
                (req.current_lean_body.rstrip() + "\n  " + compiled["lean_tactic"]).strip()
                if req.current_lean_body.strip()
                else ("  " + compiled["lean_tactic"])
            )
            ver = mw_verifier.verify(
                theorem_name=kata["theorem_name"],
                theorem_signature=kata["theorem_signature"],
                tactic_body=candidate_body,
                allow_sorry=True,
            )
            compiled["kernel_probe"] = ver.to_dict()
            return compiled
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

    @app.post("/api/ai/annotate-proof")
    def ai_annotate_proof(req: AnnotateRequest, request: Request, response: Response) -> dict[str, Any]:
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"ai:{sid}")
        kata = mw_store.get_kata(req.kata_id)
        if kata is None:
            raise HTTPException(status_code=404, detail=f"Unknown kata {req.kata_id!r}")
        try:
            return mw_gemini.annotate_proof(
                theorem_signature=kata["theorem_signature"],
                lean_body=req.lean_body,
            )
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

    @app.post("/api/ai/generate-kata")
    def ai_generate_kata(req: GenerateKataRequest, request: Request, response: Response) -> dict[str, Any]:
        """Kata Studio: Gemini drafts a formal Kata -> Lean 4 kernel verifies it before publishing!"""
        sid = get_or_issue_solver_id(request, response)
        limiter.check(f"ai:{sid}")
        try:
            draft = mw_gemini.generate_kata(topic_prompt=req.topic_prompt)
        except Exception as exc:
            raise HTTPException(status_code=503, detail=str(exc))

        ver = mw_verifier.verify(
            theorem_name=draft["theorem_name"],
            theorem_signature=draft["theorem_signature"],
            tactic_body=draft["reference_solution"],
            allow_sorry=False,
        )
        published_kata = None
        if ver.verified:
            kata_id = f"custom_{uuid.uuid4().hex[:8]}"
            fitch_starter = lean_to_fitch("  -- prove or disprove here", theorem_signature=draft["theorem_signature"])
            canonical = f"theorem {draft['theorem_name']} {draft['theorem_signature']}"
            published_kata = mw_store.save_kata({
                "id": kata_id,
                "world": draft["world"],
                "kyu": draft["kyu"],
                "title": draft["title"],
                "polarity": draft["polarity"],
                "prompt": draft["prompt"],
                "theorem_name": draft["theorem_name"],
                "theorem_signature": draft["theorem_signature"],
                "challenge_sha256": hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16],
                "repl_expression": draft.get("repl_expression", ""),
                "hints": [],
                "starter_lean": "  -- write your proof here",
                "starter_fitch": fitch_starter.to_dict(),
                "solved": False,
            })
        return {
            "draft": draft,
            "verification": ver.to_dict(),
            "published_kata": published_kata,
        }

    # --- Mount Agent-Native MCP Server (Streamable HTTP at /mcp) ---
    try:
        mcp = build_mcp_server(store=mw_store, verifier=mw_verifier, gemini=mw_gemini)
        app.mount("/mcp", mcp.streamable_http_app(streamable_http_path="/", stateless_http=True))
    except Exception:
        pass

    # --- Serve compiled Flutter Web (--wasm) static bundle if present ---
    dist_dir = cfg.frontend_dist_dir
    if dist_dir.is_dir() and (dist_dir / "index.html").is_file():
        @app.get("/")
        def serve_index() -> FileResponse:
            return FileResponse(dist_dir / "index.html")

        app.mount("/", StaticFiles(directory=str(dist_dir), html=True), name="flutter_web")

    return app


app = create_app()

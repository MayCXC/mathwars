"""Stateless Agent-Native MathWars MCP Server (`/mcp`, Streamable HTTP + stdio).

Exposes the exact same homoiconic Level-2 `@ops` Proof-DAG reducer, Belnap A4 4VL domain
sweep, PUCT MCTS search, zero-trust Lean 4 / `lean-beam` kernel, and RACE+RM3+MMR
`Clear` / `Clever` Solutions gallery to external AI agents as human solvers use in Flutter.
"""

from __future__ import annotations

import json
from typing import Any

from mcp.server.mcpserver import MCPServer

from .cas import evaluate_algebra_repl
from .fitch import compute_proof_metrics
from .gemini_service import GeminiService
from .lean_kernel import LeanKernelVerifier
from .mcts import compute_state_id, run_mcts_search
from .sheet import (
    Sheet,
    lean_to_sheet,
    mark_sheet_kernel_verified,
    parse_level2_op,
    reduce_sheet,
    sheet_to_fitch_scope,
    sheet_to_lean,
)
from .store import MathWarsStore


def execute_dag_step(
    *,
    store: MathWarsStore,
    verifier: LeanKernelVerifier,
    sequent: dict[str, Any],
    parent_state_id: str | None,
    raw_op: str | list[Any],
    verify_kernel: bool = False,
) -> dict[str, Any]:
    """Shared stateless Proof-DAG transition reducer used identically by REST and `/mcp`."""
    parent = store.get_proof_node(parent_state_id) if parent_state_id else store.ensure_root_proof_node(sequent)
    if parent is None:
        parent = store.ensure_root_proof_node(sequent)

    op = parse_level2_op(raw_op)
    parent_sheet = Sheet.from_dict(parent["sheet"])
    child_sheet = reduce_sheet(parent_sheet, op)
    compiled = sheet_to_lean(child_sheet)
    state_id = compute_state_id(sequent["id"], parent["state_id"], op)

    ver_dict: dict[str, Any] | None = None
    if verify_kernel:
        ver = verifier.verify(
            theorem_name=sequent["theorem_name"],
            theorem_signature=sequent["theorem_signature"],
            tactic_body=compiled.tactic_body,
            line_to_fitch_id=compiled.line_to_fitch_id,
            allow_sorry=True,
        )
        err_ids = {d.fitch_line_id for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id}
        full_ver = ver.verified
        if not full_ver and ver.kernel_available:
            # Check strict 0-sorry verification too
            strict_ver = verifier.verify(
                theorem_name=sequent["theorem_name"],
                theorem_signature=sequent["theorem_signature"],
                tactic_body=compiled.tactic_body,
                line_to_fitch_id=compiled.line_to_fitch_id,
                allow_sorry=False,
            )
            if strict_ver.verified:
                ver = strict_ver
                full_ver = True
        mark_sheet_kernel_verified(child_sheet, error_fitch_ids=err_ids, full_verified=full_ver)
        ver_dict = ver.to_dict()

    saved = store.upsert_proof_node(
        {
            "state_id": state_id,
            "sequent_id": sequent["id"],
            "parent_id": parent["state_id"],
            "op": op,
            "prior": 0.5,
            "sheet": child_sheet.to_dict(),
            "lean_body": compiled.tactic_body,
            "verification": ver_dict,
        }
    )
    return saved


def build_mcp_server(
    *,
    store: MathWarsStore,
    verifier: LeanKernelVerifier,
    gemini: GeminiService,
) -> MCPServer:
    """Create the stateless MathWars MCP server sharing store, Lean 4 kernel, and Gemini service."""
    mcp = MCPServer("mathwars")

    @mcp.tool()
    def list_sequents(solver_id: str = "agent_default") -> str:
        """List all MathWars Sequents across Fitch Logic, Applied Algebra, Number Theory, and Prove or Disprove."""
        return json.dumps(store.list_sequents(solver_id=solver_id), indent=2)

    @mcp.tool()
    def get_sequent(sequent_id: str, solver_id: str = "agent_default") -> str:
        """Fetch full Sequent statement, locked Lean 4 signature, MathJSON AST, starter Fitch Sheet, and root DAG state_id."""
        seq = store.get_sequent(sequent_id, solver_id=solver_id)
        if seq is None:
            return json.dumps({"error": f"Unknown sequent_id: {sequent_id}"})
        return json.dumps(seq, indent=2)

    @mcp.tool()
    def step_proof_dag(
        sequent_id: str,
        op_sexpr: str,
        parent_state_id: str = "",
        verify_kernel: bool = True,
    ) -> str:
        """Apply a homoiconic Level-2 `@op` (e.g. `(@add claim "0 <= (a-b)*(a-b)" Have "omega")`, `(@invert c2)`, `(@domain a -5 5)`) to the Proof-DAG."""
        seq = store.get_sequent(sequent_id)
        if seq is None:
            return json.dumps({"error": f"Unknown sequent_id: {sequent_id}"})
        try:
            node = execute_dag_step(
                store=store,
                verifier=verifier,
                sequent=seq,
                parent_state_id=parent_state_id or None,
                raw_op=op_sexpr,
                verify_kernel=verify_kernel,
            )
            return json.dumps(node, indent=2)
        except Exception as exc:
            return json.dumps({"error": str(exc)})

    @mcp.tool()
    def search_proof_mcts(
        sequent_id: str,
        root_state_id: str = "",
        rollouts: int = 2,
    ) -> str:
        """Run online PUCT MCTS with Belnap 4VL `<1ms` pre-pruning over the Proof-DAG CRDT."""
        seq = store.get_sequent(sequent_id)
        if seq is None:
            return json.dumps({"error": f"Unknown sequent_id: {sequent_id}"})
        rid = root_state_id or seq["root_state_id"]
        res = run_mcts_search(
            sequent=seq,
            root_state_id=rid,
            store=store,
            verifier=verifier,
            gemini=gemini,
            rollouts=rollouts,
        )
        return json.dumps(res, indent=2)

    @mcp.tool()
    def explore_algebra(expression: str) -> str:
        """Evaluate an expression/inequality in the Explanaria + SymPy engine (MathJSON pods + exact Belnap 4VL countermodel probe)."""
        try:
            res = evaluate_algebra_repl(expression)
            res["plot"] = {
                "primary_var": res["plot"]["primary_var"],
                "x_min": res["plot"]["x_min"],
                "x_max": res["plot"]["x_max"],
                "series_count": len(res["plot"]["series"]),
            }
            return json.dumps(res, indent=2)
        except Exception as exc:
            return json.dumps({"error": str(exc)})

    @mcp.tool()
    def check_proof(sequent_id: str, lean_body: str, allow_sorry: bool = True) -> str:
        """Type-check an in-progress Lean 4 tactic body against the locked Sequent signature and return structured `lean-beam` ProofState goals."""
        seq = store.get_sequent(sequent_id)
        if seq is None:
            return json.dumps({"error": f"Unknown sequent_id: {sequent_id}"})
        res = verifier.verify(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            tactic_body=lean_body,
            allow_sorry=allow_sorry,
        )
        return json.dumps(res.to_dict(), indent=2)

    @mcp.tool()
    def submit_solution(
        sequent_id: str,
        lean_body: str,
        solver_id: str = "agent_default",
        author_label: str = "MCP Solver",
        commentary: str = "",
    ) -> str:
        """Verify (`0 sorry`, standard axioms only) and submit a Lean 4 Solution, unlocking the RACE+RM3+MMR Solutions view."""
        seq = store.get_sequent(sequent_id)
        if seq is None:
            return json.dumps({"error": f"Unknown sequent_id: {sequent_id}"})
        ver = verifier.verify(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            tactic_body=lean_body,
            allow_sorry=False,
        )
        if not ver.verified:
            return json.dumps({"accepted": False, "verification": ver.to_dict()}, indent=2)

        sheet = lean_to_sheet(
            lean_body,
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
        )
        mark_sheet_kernel_verified(sheet, full_verified=True)
        fitch_tree = sheet_to_fitch_scope(sheet)
        metrics = compute_proof_metrics(lean_body, fitch_tree, list(ver.axioms))
        rubric = gemini.score_proof_rubric(
            theorem_signature=seq["theorem_signature"],
            lean_body=lean_body,
            commentary=commentary,
        )
        emb, emb_src = gemini.embed_proof_style(
            lean_body=lean_body,
            fitch_summary=fitch_tree.title,
            commentary=commentary,
            rubric=rubric,
            channel="mcp",
        )
        sol = store.record_verified_submission(
            sequent_id=sequent_id,
            theorem_signature=seq["theorem_signature"],
            solver_id=solver_id,
            author_label=author_label,
            lean_body=lean_body,
            sheet_dict=sheet.to_dict(),
            fitch_tree=fitch_tree.to_dict(),
            metrics=metrics,
            embedding=emb,
            embedding_source=emb_src,
            rubric=rubric,
            commentary=commentary,
            channel="mcp",
        )
        return json.dumps(
            {
                "accepted": True,
                "solution_id": sol["id"],
                "solver_count": sol["solver_count"],
                "metrics": metrics,
                "rubric": rubric,
                "verification": ver.to_dict(),
            },
            indent=2,
        )

    @mcp.tool()
    def get_solutions(
        sequent_id: str,
        solver_id: str = "agent_default",
        axis: str = "balanced",
        mmr_lambda: float = 0.72,
    ) -> str:
        """Read post-solve Solutions ranked for this solver's RACE+RM3+MMR profile (`axis`: 'balanced' | 'clear' | 'clever')."""
        return json.dumps(
            store.get_ranked_gallery(
                sequent_id=sequent_id,
                viewer_id=solver_id,
                axis=axis,
                mmr_lambda=mmr_lambda,
            ),
            indent=2,
        )

    @mcp.tool()
    def vote_solution(
        solution_id: str,
        axis: str,
        solver_id: str = "agent_default",
    ) -> str:
        """Cast a Clear ('clear') or Clever ('clever') vote after solving the Sequent."""
        try:
            res = store.vote_solution(solution_id=solution_id, solver_id=solver_id, axis=axis, value=1.0)
            return json.dumps(res, indent=2)
        except Exception as exc:
            return json.dumps({"error": str(exc)})

    return mcp

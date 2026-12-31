"""Agent-native MathWars MCP server (FastMCP / Streamable HTTP + stdio).

Lets any AI agent (Hermes, Antigravity, Codex, Claude, Gemini) solve, verify, vote on,
and explore Katas over the exact same zero-trust Lean 4 kernel and RACE+RM3+MMR
gallery as human solvers in the Flutter Fitch workbench.
"""

from __future__ import annotations

import json

from mcp.server.mcpserver import MCPServer

from .cas import evaluate_algebra_repl
from .fitch import compute_proof_metrics, lean_to_fitch
from .gemini_service import GeminiService
from .lean_kernel import LeanKernelVerifier
from .store import MathWarsStore


def build_mcp_server(
    *,
    store: MathWarsStore,
    verifier: LeanKernelVerifier,
    gemini: GeminiService,
) -> MCPServer:
    """Create the MathWars MCP server sharing the live store, Lean 4 kernel, and Gemini service."""
    mcp = MCPServer("mathwars")

    @mcp.tool()
    def list_katas(solver_id: str = "agent_default") -> str:
        """List all available MathWars Katas across Logic, Algebra, Number Theory, and Prove-or-Disprove."""
        return json.dumps(store.list_katas(solver_id=solver_id), indent=2)

    @mcp.tool()
    def get_kata(kata_id: str, solver_id: str = "agent_default") -> str:
        """Fetch full Kata statement, locked Lean 4 signature, starter Fitch tree, and REPL expression."""
        kata = store.get_kata(kata_id, solver_id=solver_id)
        if kata is None:
            return json.dumps({"error": f"Unknown kata_id: {kata_id}"})
        return json.dumps(kata, indent=2)

    @mcp.tool()
    def explore_algebra(expression: str) -> str:
        """Evaluate an expression/inequality in the Applied Algebra REPL (SymPy symbolic pods + counterexample probe)."""
        try:
            res = evaluate_algebra_repl(expression)
            # Omit dense curve points in agent MCP output to keep tokens compact
            res["plot"] = {"x_min": res["plot"]["x_min"], "x_max": res["plot"]["x_max"], "series_count": len(res["plot"]["series"])}
            return json.dumps(res, indent=2)
        except Exception as exc:
            return json.dumps({"error": str(exc)})

    @mcp.tool()
    def check_proof(kata_id: str, lean_body: str, allow_sorry: bool = True) -> str:
        """Type-check an in-progress Lean 4 tactic body against the locked Kata theorem and return diagnostics."""
        kata = store.get_kata(kata_id)
        if kata is None:
            return json.dumps({"error": f"Unknown kata_id: {kata_id}"})
        res = verifier.verify(
            theorem_name=kata["theorem_name"],
            theorem_signature=kata["theorem_signature"],
            tactic_body=lean_body,
            allow_sorry=allow_sorry,
        )
        return json.dumps(res.to_dict(), indent=2)

    @mcp.tool()
    def submit_solution(
        kata_id: str,
        lean_body: str,
        solver_id: str = "agent_default",
        author_label: str = "MCP Agent",
        commentary: str = "",
    ) -> str:
        """Verify (0 sorry, standard axioms only) and submit a Lean 4 solution, unlocking the Solutions Gallery."""
        kata = store.get_kata(kata_id)
        if kata is None:
            return json.dumps({"error": f"Unknown kata_id: {kata_id}"})
        ver = verifier.verify(
            theorem_name=kata["theorem_name"],
            theorem_signature=kata["theorem_signature"],
            tactic_body=lean_body,
            allow_sorry=False,
        )
        if not ver.verified:
            return json.dumps({"accepted": False, "verification": ver.to_dict()}, indent=2)

        fitch_tree = lean_to_fitch(lean_body, theorem_signature=kata["theorem_signature"])
        metrics = compute_proof_metrics(lean_body, fitch_tree, list(ver.axioms))
        rubric = gemini.score_proof_rubric(
            theorem_signature=kata["theorem_signature"],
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
            kata_id=kata_id,
            theorem_signature=kata["theorem_signature"],
            solver_id=solver_id,
            author_label=author_label,
            lean_body=lean_body,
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
    def get_solutions_gallery(
        kata_id: str,
        solver_id: str = "agent_default",
        axis: str = "balanced",
        mmr_lambda: float = 0.72,
    ) -> str:
        """Read the post-solve Solutions Gallery ranked specifically for this solver's RACE+RM3+MMR profile."""
        return json.dumps(
            store.get_ranked_gallery(
                kata_id=kata_id,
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
        """Cast a Best Practice ('best_practice') or Clever ('clever') vote after solving the Kata."""
        try:
            res = store.vote_solution(solution_id=solution_id, solver_id=solver_id, axis=axis, value=1.0)
            return json.dumps(res, indent=2)
        except Exception as exc:
            return json.dumps({"error": str(exc)})

    return mcp

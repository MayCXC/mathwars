"""Stateless Agent-Native MathWars MCP Server (`/mcp`, Tools + Prompts + Resources).

Unifies external `/mcp` (Streamable HTTP + stdio) and the built-in browser `Agent · MCP`
workbench over one shared toolset, prompt library, resource catalog, and persistent
per-solver memory store:
- `@mcp.tool()`    : `list_sequents`, `get_sequent`, `step_proof_dag`, `search_proof_mcts`,
                     `explore_algebra`, `check_proof`, `submit_solution`, `get_solutions`,
                     `vote_solution`, `save_memory`, `recall_memory`
- `@mcp.prompt()`  : `fitch_guided_derivation`, `countermodel_witness_audit`,
                     `algebra_identity_probe`, `clear_vs_clever_critique`
- `@mcp.resource()`: `mathwars://sequents`, `mathwars://sequents/{sequent_id}/dag`,
                     `mathwars://solvers/{solver_id}/memories`, `mathwars://spec/homoiconic-ops`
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

HOMOICONIC_OPS_SPEC = """MathWars Proof-DAG Operations & MathJSON Reference:
- (@sheet [<cell_dicts>])                         : Commit an updated Fitch cell list to the Proof-DAG
- (@add claim "<formula>" <Rule> "<lean_tactic>") : Append a claim row to the Fitch derivation
- (@add let "<formula>" Let "rfl")                : Add a defined term row
- (@subproof "<hypothesis_prop>" <depth>)         : Open a Fitch 1952 subordinate proof bar `|`
- (@indent <cell_id> <+1|-1>)                     : Move row deeper or shallower across vertical bars
- (@plot <cell_id> [true|false])                  : Toggle Desmos/Rich-Probe figure projection for a row
- (@domain <var> <lo> <hi> <num_items>)           : Update flagged variable domain interval
- (@negate <cell_id>)                             : Negate a universally counterexampled row
- (@lean "<tactic_script>")                       : Replace derivation with a Lean 4 tactic script
- (@fitch "<fitch_lines>")                        : Parse canonical Fitch text into the Proof-DAG
"""

AGENT_TOOL_DECLARATIONS: list[dict[str, Any]] = [
    {
        "type": "function",
        "name": "explore_algebra",
        "description": "Evaluate an algebraic expression, identity, or inequality in SymPy to inspect symbolic forms and exact rational countermodel witnesses.",
        "parameters": {
            "type": "object",
            "properties": {
                "expression": {
                    "type": "string",
                    "description": "Expression or relation, e.g. '3*a*b <= a^2 + b^2' or 'x^2 + x + 41'.",
                },
            },
            "required": ["expression"],
        },
    },
    {
        "type": "function",
        "name": "step_proof_dag",
        "description": "Apply a homoiconic Level-2 @op S-expression to advance, branch, or invert the solver's live Fitch Proof-DAG state.",
        "parameters": {
            "type": "object",
            "properties": {
                "op_sexpr": {
                    "type": "string",
                    "description": "Homoiconic op, e.g. '(@add claim \"0 <= (a - b) * (a - b)\" Have \"exact MathWars.int_sq_nonneg (a - b)\")' or '(@invert c2)'.",
                },
                "verify_kernel": {
                    "type": "boolean",
                    "description": "Whether to immediately type-check the resulting state in the Lean 4 kernel.",
                },
            },
            "required": ["op_sexpr"],
        },
    },
    {
        "type": "function",
        "name": "check_proof",
        "description": "Type-check a candidate Lean 4 tactic script against the active Sequent's locked theorem signature in the zero-trust Lean 4 kernel.",
        "parameters": {
            "type": "object",
            "properties": {
                "lean_body": {"type": "string", "description": "Lean 4 tactic body (without theorem header)."},
                "allow_sorry": {"type": "boolean", "description": "Allow sorry holes for partial checking."},
            },
            "required": ["lean_body"],
        },
    },
    {
        "type": "function",
        "name": "search_proof_mcts",
        "description": "Run online PUCT MCTS rollouts with exact witness pre-pruning from the active Proof-DAG node.",
        "parameters": {
            "type": "object",
            "properties": {
                "rollouts": {"type": "integer", "description": "Number of MCTS rollouts (1..4)."},
            },
            "required": [],
        },
    },
    {
        "type": "function",
        "name": "save_memory",
        "description": "Persist a reusable mathematical lemma, countermodel witness, or proof strategy note into the solver's durable memory store.",
        "parameters": {
            "type": "object",
            "properties": {
                "title": {"type": "string", "description": "Short label for the memory note."},
                "content": {
                    "type": "string",
                    "description": "Reusable insight, tactic recipe, or witness explanation.",
                },
                "formula": {
                    "type": "string",
                    "description": "Optional math formula rendered via MathJSON (e.g. '0 <= (a - b)^2').",
                },
            },
            "required": ["title", "content"],
        },
    },
    {
        "type": "function",
        "name": "recall_memory",
        "description": "Search the solver's persistent mathematical memory notes by keyword.",
        "parameters": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "description": "Optional keyword filter (empty returns recent notes)."},
            },
            "required": [],
        },
    },
]

MCP_PROMPTS_META: list[dict[str, str]] = [
    {
        "name": "fitch_guided_derivation",
        "title": "Fitch Subordinate Proof Plan",
        "description": "Decompose the active Sequent into Fitch 1952 hypotheses, subordinate bars, and intermediate lemmas.",
    },
    {
        "name": "countermodel_witness_audit",
        "title": "Counterexample & Hypothesis Audit",
        "description": "Audit domain counterexamples and hypothesis satisfaction sets in exact rational arithmetic.",
    },
    {
        "name": "algebra_identity_probe",
        "title": "Domain & Algebra Identity Probe",
        "description": "Probe symbolic differences, factorings, and roots in SymPy to synthesize a calc/have step.",
    },
    {
        "name": "clear_vs_clever_critique",
        "title": "Clear vs Clever Proof Critique",
        "description": "Compare explicit constructive Fitch legibility (Clear) against term/tactic economy (Clever).",
    },
]

MCP_RESOURCES_META: list[dict[str, str]] = [
    {
        "uri": "mathwars://sequents",
        "name": "Sequents Catalog",
        "description": "All Sequents across Fitch Logic, Applied Algebra, Number Theory, and Prove or Disprove.",
    },
    {
        "uri": "mathwars://sequents/{sequent_id}/dag",
        "name": "Sequent Proof-DAG CRDT",
        "description": "Content-addressed Proof-DAG states, Curry-Howard cell statuses, and MCTS Q-values.",
    },
    {
        "uri": "mathwars://solvers/{solver_id}/memories",
        "name": "Persistent Solver Memory",
        "description": "Durable mathematical notes, lemmas, and countermodel witnesses saved for a solver.",
    },
    {
        "uri": "mathwars://spec/homoiconic-ops",
        "name": "Homoiconic Level-2 @ops Reference",
        "description": "Grammar and semantics of MathWars Level-2 reflective operations.",
    },
]


def get_mcp_catalog() -> dict[str, Any]:
    """Return structured descriptor of all registered MCP Tools, Prompts, and Resources."""
    return {
        "server": "mathwars",
        "endpoint": "/mcp",
        "transport": "streamable-http (stateless)",
        "tools": [
            {"name": t["name"], "description": t["description"], "parameters": t["parameters"]}
            for t in AGENT_TOOL_DECLARATIONS
        ]
        + [
            {"name": "list_sequents", "description": "List all MathWars Sequents across 4 Theories."},
            {
                "name": "get_sequent",
                "description": "Fetch Sequent signature, MathJSON AST, and root Proof-DAG state_id.",
            },
            {"name": "submit_solution", "description": "Verify (0 sorry, standard axioms) and submit a Solution."},
            {
                "name": "get_solutions",
                "description": "Read post-solve Solutions ranked via RACE+RM3+MMR (Clear vs Clever).",
            },
            {"name": "vote_solution", "description": "Cast a Clear or Clever vote into the solution's RACE sketch."},
        ],
        "prompts": MCP_PROMPTS_META,
        "resources": MCP_RESOURCES_META,
    }


def render_mcp_prompt(
    *,
    prompt_name: str,
    store: MathWarsStore,
    sequent_id: str,
    state_id: str = "",
    expression: str = "",
) -> str:
    """Render one of the 4 official MCP prompt templates hydrated with live Proof-DAG state."""
    seq = store.get_sequent(sequent_id)
    if seq is None:
        raise KeyError(f"Unknown sequent_id {sequent_id!r}")
    node = store.get_proof_node(state_id) if state_id else store.ensure_root_proof_node(seq)
    if node is None:
        node = store.ensure_root_proof_node(seq)
    sheet = node["sheet"]
    fitch_txt = sheet.get("fitch_text", "")
    lat_sum = sheet.get("lattice_summary", {})
    lean_body = node.get("lean_body", "")

    if prompt_name == "fitch_guided_derivation":
        return (
            f"Guide a constructive Fitch 1952 derivation for Sequent `{seq['title']}` "
            f"(`theorem {seq['theorem_name']} {seq['theorem_signature']}`).\n"
            f"Current Proof-DAG state `{node['state_id']}`:\n```\n{fitch_txt}\n```\n"
            "Identify the next subordinate proof hypothesis or intermediate `have` claim, "
            "verify it with `check_proof` or `step_proof_dag`, and keep `0 sorry`."
        )
    if prompt_name == "countermodel_witness_audit":
        return (
            f"Audit Sequent `{seq['title']}` (`{seq['theorem_signature']}`) across the (p, r) lattice "
            f"(current summary: {lat_sum}).\n"
            f"Sheet:\n```\n{fitch_txt}\n```\n"
            "Use `explore_algebra` to test candidate inequalities for exact rational counterexamples, "
            "explain whether `@negate`, opening a `¬I` subordinate proof, or strengthening an enclosing hypothesis applies, "
            "and save reusable counterexamples via `save_memory`."
        )
    if prompt_name == "algebra_identity_probe":
        target_expr = (
            expression or seq.get("repl_expression") or seq["goal_formula"]
            if "goal_formula" in seq
            else (expression or seq.get("repl_expression") or seq["theorem_signature"])
        )
        return (
            f"Use `explore_algebra` on `{target_expr}` for Sequent `{seq['title']}` (`{seq['theorem_signature']}`).\n"
            "Inspect symbolic difference/factoring pods, translate the algebraic identity into a clean "
            "Fitch `have` or `calc` step via `step_proof_dag`, and record any reusable identity via `save_memory`."
        )
    if prompt_name == "clear_vs_clever_critique":
        return (
            f"Critique the current derivation for `{seq['title']}` (`{seq['theorem_signature']}`) across "
            "MathWars' two rating axes (`Clear` legibility vs `Clever` economy):\n"
            f"```lean\n{lean_body}\n```\n"
            "Check kernel validity with `check_proof`, then contrast a human-readable explicit Fitch decomposition "
            "against a minimal constructive term or `grind`/`omega` proof."
        )
    raise KeyError(f"Unknown MCP prompt {prompt_name!r}")


def execute_dag_step(
    *,
    store: MathWarsStore,
    verifier: LeanKernelVerifier,
    sequent: dict[str, Any],
    parent_state_id: str | None,
    raw_op: str | list[Any],
    verify_kernel: bool = False,
) -> dict[str, Any]:
    """Shared stateless Proof-DAG transition reducer used identically by REST, Agent, and `/mcp`."""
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
        err_msgs = {d.fitch_line_id: d.message for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id}
        full_ver = ver.verified
        if ver.kernel_available or err_msgs:
            mark_sheet_kernel_verified(
                child_sheet,
                error_fitch_ids=set(err_msgs.keys()),
                error_messages=err_msgs,
                full_verified=full_ver,
            )
        ver_dict = ver.to_dict()

    return store.upsert_proof_node(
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


def execute_agent_tool(
    *,
    tool_name: str,
    arguments: dict[str, Any],
    store: MathWarsStore,
    verifier: LeanKernelVerifier,
    gemini: GeminiService,
    solver_id: str,
    sequent_id: str,
    current_state_id: str | None,
) -> tuple[dict[str, Any], str | None]:
    """Execute one MCP tool call on behalf of the built-in Agent · MCP session.

    Returns `(tool_result_dict, updated_state_id_if_dag_changed)`.
    """
    seq = store.get_sequent(sequent_id)
    if tool_name == "explore_algebra":
        expr = str(arguments.get("expression") or "").strip()
        res = evaluate_algebra_repl(expr)
        compact = {
            "expression": res["expression"],
            "math_json": res["math_json"],
            "lattice": res["lattice"],
            "witness": res["witness"],
            "counterexample_witness": res["counterexample_witness"],
            "pods": [{"title": p["title"], "text": p["text"], "math_json": p["math_json"]} for p in res["pods"]],
            "suggested_lean_step": res["suggested_lean_step"],
        }
        return compact, None

    if tool_name == "step_proof_dag":
        if seq is None:
            return {"error": f"Unknown sequent {sequent_id!r}"}, None
        op_s = str(arguments.get("op_sexpr") or "")
        ver_k = bool(arguments.get("verify_kernel", True))
        node = execute_dag_step(
            store=store,
            verifier=verifier,
            sequent=seq,
            parent_state_id=current_state_id,
            raw_op=op_s,
            verify_kernel=ver_k,
        )
        return {
            "state_id": node["state_id"],
            "lean_body": node["lean_body"],
            "lattice_summary": node["sheet"]["lattice_summary"],
            "reflection_log": node["sheet"].get("reflection_log", ""),
            "verification": node.get("verification"),
        }, node["state_id"]

    if tool_name == "check_proof":
        if seq is None:
            return {"error": f"Unknown sequent {sequent_id!r}"}, None
        body = str(arguments.get("lean_body") or "")
        allow_s = bool(arguments.get("allow_sorry", True))
        ver = verifier.verify(
            theorem_name=seq["theorem_name"],
            theorem_signature=seq["theorem_signature"],
            tactic_body=body,
            allow_sorry=allow_s,
        )
        return ver.to_dict(), None

    if tool_name == "search_proof_mcts":
        if seq is None:
            return {"error": f"Unknown sequent {sequent_id!r}"}, None
        rollouts = max(1, min(4, int(arguments.get("rollouts", 2))))
        rid = current_state_id or seq["root_state_id"]
        res = run_mcts_search(
            sequent=seq,
            root_state_id=rid,
            store=store,
            verifier=verifier,
            gemini=gemini,
            rollouts=rollouts,
        )
        new_sid = res.get("winning_state_id") or (
            res["explored_state_ids"][-1] if res.get("explored_state_ids") else None
        )
        return {
            "explored_state_ids": res["explored_state_ids"],
            "pruned_by_witness": res["pruned_by_witness"],
            "winning_state_id": res["winning_state_id"],
            "total_dag_nodes": res["total_dag_nodes"],
        }, new_sid

    if tool_name == "save_memory":
        doc = store.add_solver_memory(
            solver_id=solver_id,
            sequent_id=sequent_id,
            title=str(arguments.get("title") or "Note"),
            content=str(arguments.get("content") or ""),
            formula=str(arguments.get("formula") or ""),
        )
        return doc, None

    if tool_name == "recall_memory":
        q = str(arguments.get("query") or "")
        return {"memories": store.list_solver_memories(solver_id, query=q, limit=12)}, None

    return {"error": f"Unsupported tool {tool_name!r}"}, None


def build_mcp_server(
    *,
    store: MathWarsStore,
    verifier: LeanKernelVerifier,
    gemini: GeminiService,
) -> MCPServer:
    """Create the stateless MathWars MCP server exposing Tools, Prompts, and Resources."""
    mcp = MCPServer("mathwars")

    # --- 1. MCP Tools ---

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
    def probe_sheet(
        sequent_id: str,
        op_sexpr: str = "",
        parent_state_id: str = "",
        focus_cell_id: str = "",
        symbol_query: str = "",
    ) -> str:
        """Statelessly probe a speculative `@op` on a Proof-DAG `state_id` (computing the 2x2 `(proved_bit, refuted_bit)` lattice, 3-state `hole_kind`, warm `lean-beam` goals, `Try this:` code actions, and workspace symbols) WITHOUT committing a Proof-DAG node."""
        seq = store.get_sequent(sequent_id)
        if seq is None:
            return json.dumps({"error": f"Unknown sequent_id: {sequent_id}"})
        try:
            parent = store.get_proof_node(parent_state_id) if parent_state_id else store.ensure_root_proof_node(seq)
            if parent is None:
                parent = store.ensure_root_proof_node(seq)
            sheet = Sheet.from_dict(parent["sheet"])
            if op_sexpr.strip():
                sheet = reduce_sheet(sheet, parse_level2_op(op_sexpr))
            compiled = sheet_to_lean(sheet)
            focus_line: int | None = None
            if focus_cell_id:
                for ln_no, cid in compiled.line_to_fitch_id.items():
                    if cid == focus_cell_id:
                        focus_line = ln_no
                        break
            ver = verifier.probe_draft_sheet(
                theorem_name=seq["theorem_name"],
                theorem_signature=seq["theorem_signature"],
                tactic_body=compiled.tactic_body,
                line_to_fitch_id=compiled.line_to_fitch_id,
                focus_body_line=focus_line,
            )
            err_msgs = {
                d.fitch_line_id: d.message for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id
            }
            if ver.kernel_available or err_msgs:
                mark_sheet_kernel_verified(
                    sheet,
                    error_fitch_ids=set(err_msgs.keys()),
                    error_messages=err_msgs,
                    full_verified=ver.verified,
                )
            sheet_dict = sheet.to_dict()
            return json.dumps(
                {
                    "parent_state_id": parent["state_id"],
                    "lean_body": compiled.tactic_body,
                    "sheet": sheet_dict,
                    "focus_cell": next((c for c in sheet_dict["cells"] if c["id"] == focus_cell_id), None),
                    "verification": ver.to_dict(),
                    "symbols": verifier.list_workspace_symbols(symbol_query) if symbol_query else [],
                },
                indent=2,
            )
        except Exception as exc:
            return json.dumps({"error": str(exc)})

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
        """Run online PUCT MCTS with exact rational witness pre-pruning over the Proof-DAG CRDT."""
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
        """Evaluate an expression or inequality in SymPy (MathJSON pods + exact rational countermodel probe)."""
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

    @mcp.tool()
    def save_memory(
        title: str,
        content: str,
        formula: str = "",
        sequent_id: str = "",
        solver_id: str = "agent_default",
    ) -> str:
        """Save a reusable mathematical lemma, countermodel witness, or tactic note to persistent solver memory."""
        doc = store.add_solver_memory(
            solver_id=solver_id,
            title=title,
            content=content,
            formula=formula,
            sequent_id=sequent_id,
        )
        return json.dumps(doc, indent=2)

    @mcp.tool()
    def recall_memory(query: str = "", solver_id: str = "agent_default") -> str:
        """Search persistent solver memory notes across Sequents."""
        return json.dumps(store.list_solver_memories(solver_id, query=query), indent=2)

    # --- 2. MCP Prompts ---

    @mcp.prompt(
        name="fitch_guided_derivation",
        description="Decompose a Sequent into Fitch 1952 subordinate proofs and verified steps.",
    )
    def prompt_fitch_guided(sequent_id: str, state_id: str = "") -> str:
        return render_mcp_prompt(
            prompt_name="fitch_guided_derivation",
            store=store,
            sequent_id=sequent_id,
            state_id=state_id,
        )

    @mcp.prompt(
        name="countermodel_witness_audit",
        description="Audit Refuted and Undecidable claims for countermodels or missing premises.",
    )
    def prompt_witness_audit(sequent_id: str, state_id: str = "") -> str:
        return render_mcp_prompt(
            prompt_name="countermodel_witness_audit",
            store=store,
            sequent_id=sequent_id,
            state_id=state_id,
        )

    @mcp.prompt(
        name="algebra_identity_probe",
        description="Probe algebraic expressions in SymPy to synthesize an intermediate have/calc step.",
    )
    def prompt_algebra_probe(sequent_id: str, expression: str = "") -> str:
        return render_mcp_prompt(
            prompt_name="algebra_identity_probe",
            store=store,
            sequent_id=sequent_id,
            expression=expression,
        )

    @mcp.prompt(
        name="clear_vs_clever_critique",
        description="Critique a derivation across Clear (constructive Fitch legibility) vs Clever (tactic economy).",
    )
    def prompt_clear_clever(sequent_id: str, state_id: str = "") -> str:
        return render_mcp_prompt(
            prompt_name="clear_vs_clever_critique",
            store=store,
            sequent_id=sequent_id,
            state_id=state_id,
        )

    # --- 3. MCP Resources ---

    @mcp.resource("mathwars://sequents", name="Sequents Catalog", mime_type="application/json")
    def resource_sequents() -> str:
        return json.dumps(store.list_sequents(), indent=2)

    @mcp.resource("mathwars://sequents/{sequent_id}/dag", name="Sequent Proof-DAG", mime_type="application/json")
    def resource_sequent_dag(sequent_id: str) -> str:
        return json.dumps(store.list_proof_nodes(sequent_id), indent=2)

    @mcp.resource("mathwars://solvers/{solver_id}/memories", name="Solver Memory", mime_type="application/json")
    def resource_solver_memories(solver_id: str) -> str:
        return json.dumps(store.list_solver_memories(solver_id), indent=2)

    @mcp.resource("mathwars://spec/homoiconic-ops", name="Homoiconic @ops Spec", mime_type="text/plain")
    def resource_ops_spec() -> str:
        return HOMOICONIC_OPS_SPEC

    return mcp

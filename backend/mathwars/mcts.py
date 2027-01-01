"""Online PUCT MCTS over the Content-Addressed Proof-DAG Join-Semilattice CRDT.

Follows `lean-beam`'s `docs/workflow/mcts-search.md` & `docs/workflow/commit-speculative.md`:
- Preserves parent `ProofSnapshot` handles (`run-at-handle` -> `run-with` via `verifier.get_state_handle`
  / `verifier.put_state_handle`) across sibling rollouts without modifying the Sequent baseline on disk.
- Releases handles on failed or superseded branches (`verifier.release_beam_handle`).
- Runs independent `#print axioms` commit confirmation (`verifier.verify(..., allow_sorry=False)` on
  `MathWarsLib/CommitCheck.lean`) only when a speculative rollout closes all open goals (`0 sorry`).
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import replace
from typing import Any

from .mathjson import unwrap_mathjson
from .sheet import (
    Sheet,
    mark_sheet_kernel_verified,
    parse_level2_op,
    reduce_sheet,
    sheet_to_lean,
)


def compute_state_id(sequent_id: str, parent_id: str | None, op: list[Any]) -> str:
    """Deterministic content-addressed Proof-DAG node hash."""
    canonical = json.dumps([sequent_id, parent_id or "ROOT", op], sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]


def puct_score(
    *,
    visits: int,
    value_sum: float,
    parent_visits: int,
    prior: float = 0.5,
    c_puct: float = 1.4,
) -> float:
    """AlphaZero / PUCT selection score balancing exploitation Q(s) and exploration U(s)."""
    q = (value_sum / visits) if visits > 0 else 0.5
    u = c_puct * prior * (math.sqrt(max(1, parent_visits)) / (1.0 + visits))
    return q + u


def _node_is_cleanly_verified(node: dict[str, Any]) -> bool:
    if not (node.get("verification") or {}).get("verified"):
        return False
    cells = (node.get("sheet") or {}).get("cells") or ()
    return not any(c.get("hole_kind") in ("empty_hole", "error_hole") for c in cells)


def select_best_leaf(nodes: dict[str, dict[str, Any]], root_id: str) -> dict[str, Any]:
    """Walk the Proof-DAG from `root_id` via PUCT until reaching an expandable node."""
    cur = nodes[root_id]
    visited: set[str] = {root_id}
    while True:
        if _node_is_cleanly_verified(cur):
            return cur
        child_ids = [cid for cid in (cur.get("children_ids") or ()) if cid in nodes and cid not in visited]
        if not child_ids:
            return cur
        parent_v = max(1, int(cur.get("visits", 1)))
        best_cid = max(
            child_ids,
            key=lambda cid: puct_score(
                visits=int(nodes[cid].get("visits", 0)),
                value_sum=float(nodes[cid].get("value_sum", 0.0)),
                parent_visits=parent_v,
                prior=float(nodes[cid].get("prior", 0.5)),
            ),
        )
        visited.add(best_cid)
        cur = nodes[best_cid]


def _structural_intro_candidate(sheet: Sheet) -> tuple[list[Any], float] | None:
    """If the active open hole has an `Implies` or `Not` head, propose opening its Fitch subordinate bar (`@intro`)."""
    open_goal = next((c for c in reversed(sheet.cells) if c.role == "goal" and c.hole_kind == "empty_hole"), None)
    if open_goal is None:
        return None
    core_u, _ = unwrap_mathjson(open_goal.math_json)
    if isinstance(core_u, list) and core_u and str(core_u[0]) in ("Implies", "Not"):
        return (["@intro", open_goal.id], 0.94)
    return None


def default_offline_candidate_ops(sheet: Sheet) -> list[tuple[list[Any], float]]:
    """Deterministic structural & algebraic candidate ops when Gemini is offline."""
    ops: list[tuple[list[Any], float]] = []
    intro_cand = _structural_intro_candidate(sheet)
    if intro_cand is not None:
        ops.append(intro_cand)
    for c in sheet.cells:
        if c.counterexample is not None and c.witness is None:
            ops.append((["@negate", c.id], 0.85))
    open_goal = next((c for c in reversed(sheet.cells) if c.role == "goal" and c.hole_kind == "empty_hole"), None)
    if open_goal is not None:
        for rule_name, tac, prio in (
            ("Grind", "first | omega | grind", 0.65),
            ("Decide", "decide", 0.45),
            ("Assumption", "assumption", 0.40),
        ):
            ops.append((["@edit", open_goal.id, {"rule": rule_name, "tactic": tac}], prio))
        return ops[:4]
    return ops[:4]


def _extract_incremental_tactic_delta(parent_body: str, child_body: str) -> tuple[str, str] | None:
    """If `child_body` extends `parent_body` at the trailing open `sorry` slot, split `(prefix, delta)`."""
    p_lines = [ln for ln in (parent_body or "").splitlines() if ln.strip() and ln.strip() != "sorry"]
    c_lines = [ln for ln in (child_body or "").splitlines() if ln.strip() and ln.strip() != "sorry"]
    if len(c_lines) > len(p_lines) and c_lines[: len(p_lines)] == p_lines:
        return "\n".join(p_lines), "\n".join(c_lines[len(p_lines) :])
    return None


def run_mcts_search(
    *,
    sequent: dict[str, Any],
    root_state_id: str,
    store: Any,
    verifier: Any,
    gemini: Any,
    rollouts: int = 2,
) -> dict[str, Any]:
    """Execute `rollouts` online PUCT MCTS iterations persisted into the Proof-DAG CRDT."""
    sequent_id = sequent["id"]
    explored_new: list[str] = []
    pruned_by_witness: list[dict[str, Any]] = []
    winning_state_id: str | None = None

    get_handle = getattr(verifier, "get_state_handle", lambda _sid: None)
    put_handle = getattr(verifier, "put_state_handle", lambda _sid, _h: None)
    release_handle = getattr(verifier, "release_beam_handle", lambda _h: False)

    for _ in range(max(1, min(6, int(rollouts)))):
        dag_list = store.list_proof_nodes(sequent_id)
        nodes = {n["state_id"]: n for n in dag_list}
        if root_state_id not in nodes:
            break

        leaf = select_best_leaf(nodes, root_state_id)
        if _node_is_cleanly_verified(leaf):
            winning_state_id = leaf["state_id"]
            store.backprop_proof_node(leaf["state_id"], value=1.0)
            break

        sheet = Sheet.from_dict(leaf["sheet"])
        compiled_cur = sheet_to_lean(sheet)
        parent_handle = get_handle(leaf["state_id"])

        candidates: list[tuple[list[Any], float]] = []
        intro_cand = _structural_intro_candidate(sheet)
        if intro_cand is not None:
            candidates.append(intro_cand)
        if gemini is not None and gemini.configured:
            try:
                proposals = gemini.propose_mcts_ops(
                    theorem_signature=sequent["theorem_signature"],
                    current_lean_body=compiled_cur.tactic_body,
                    homoiconic_fitch=sheet.to_dict()["fitch_text"],
                    k=3,
                )
                for p in proposals:
                    parsed_op = parse_level2_op(p["op"])
                    # Filter out term-mode lambda shortcuts on `Implies`/`Not` goals so Fitch bars unfold structurally
                    if intro_cand is not None and any("fun " in str(part) for part in parsed_op):
                        continue
                    candidates.append((parsed_op, float(p.get("prior", 0.5))))
            except Exception:
                candidates.extend(default_offline_candidate_ops(sheet))
        else:
            candidates = default_offline_candidate_ops(sheet)

        best_child_val = 0.2
        expanded_any = False

        for op, prior in candidates:
            child_id = compute_state_id(sequent_id, leaf["state_id"], op)
            if child_id in nodes:
                continue
            try:
                child_sheet = reduce_sheet(sheet, op)
            except Exception:
                continue

            bad_cell = next(
                (
                    c
                    for c in reversed(child_sheet.cells)
                    if c.role in ("claim", "calc", "goal") and (c.counterexample is not None or c.vacuous_hypotheses)
                ),
                None,
            )
            if op[0] == "@add" and bad_cell is not None:
                pruned_by_witness.append(
                    {
                        "op": op,
                        "lattice": bad_cell.lattice,
                        "counterexample": bad_cell.counterexample,
                        "witness": bad_cell.witness,
                    }
                )
                continue

            compiled = sheet_to_lean(child_sheet)
            has_open_holes = any(c.hole_kind == "empty_hole" for c in child_sheet.cells)
            delta_pair = _extract_incremental_tactic_delta(compiled_cur.tactic_body, compiled.tactic_body)

            if delta_pair is not None:
                prefix_body, delta_tactic = delta_pair
                probe_ver = verifier.beam_branch_probe(
                    theorem_name=sequent["theorem_name"],
                    theorem_signature=sequent["theorem_signature"],
                    prefix_tactic_body=prefix_body,
                    candidate_tactic=delta_tactic,
                    parent_handle=parent_handle,
                    allow_sorry=has_open_holes,
                )
            else:
                probe_ver = verifier.beam_branch_probe(
                    theorem_name=sequent["theorem_name"],
                    theorem_signature=sequent["theorem_signature"],
                    prefix_tactic_body="",
                    candidate_tactic=compiled.tactic_body,
                    parent_handle=None,
                    allow_sorry=has_open_holes,
                )

            has_probe_error = any(d.severity == "error" for d in probe_ver.diagnostics)
            if has_probe_error:
                if probe_ver.beam_handle:
                    release_handle(probe_ver.beam_handle)
                ver = probe_ver
            elif not has_open_holes and probe_ver.verified:
                # Commit-speculative handoff: confirm complete proof + `#print axioms` on `CommitCheck.lean`
                if probe_ver.beam_handle:
                    release_handle(probe_ver.beam_handle)
                ver = verifier.verify(
                    theorem_name=sequent["theorem_name"],
                    theorem_signature=sequent["theorem_signature"],
                    tactic_body=compiled.tactic_body,
                    line_to_fitch_id=compiled.line_to_fitch_id,
                    allow_sorry=False,
                )
            else:
                # Valid intermediate proof state: preserve `beam_handle` for child continuations!
                if probe_ver.beam_handle:
                    put_handle(child_id, probe_ver.beam_handle)
                ver = probe_ver

            if has_open_holes or has_probe_error:
                ver = replace(ver, verified=False)

            err_msgs = {
                d.fitch_line_id: d.message for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id
            }
            if has_probe_error and not err_msgs:
                # Attribute step failure to the last non-open modified cell so the sheet reflects `error_hole`
                last_filled = next(
                    (
                        c
                        for c in reversed(child_sheet.cells)
                        if c.role in ("claim", "calc", "goal") and c.hole_kind != "empty_hole"
                    ),
                    None,
                )
                if last_filled is not None and ver.error_reason:
                    err_msgs[last_filled.id] = ver.error_reason

            if ver.kernel_available or err_msgs:
                mark_sheet_kernel_verified(
                    child_sheet,
                    error_fitch_ids=set(err_msgs.keys()),
                    error_messages=err_msgs,
                    full_verified=ver.verified,
                )

            if ver.verified:
                val = 1.0
            elif not ver.kernel_available:
                val = 0.6 if bad_cell is None else 0.1
            elif has_probe_error and not any("unsolved goals" in d.message for d in ver.diagnostics):
                val = 0.15
            elif gemini is not None and gemini.configured:
                val = gemini.score_open_state_value(
                    theorem_signature=sequent["theorem_signature"],
                    lean_body=compiled.tactic_body,
                    goal_summary=ver.goal_summary,
                )
            else:
                val = 0.55

            store.upsert_proof_node(
                {
                    "state_id": child_id,
                    "sequent_id": sequent_id,
                    "parent_id": leaf["state_id"],
                    "op": op,
                    "prior": round(prior, 4),
                    "sheet": child_sheet.to_dict(),
                    "lean_body": compiled.tactic_body,
                    "verification": ver.to_dict(),
                }
            )
            store.backprop_proof_node(child_id, value=val)
            explored_new.append(child_id)
            expanded_any = True
            best_child_val = max(best_child_val, val)
            if ver.verified:
                winning_state_id = child_id
                break

        if not expanded_any:
            store.backprop_proof_node(leaf["state_id"], value=best_child_val)
        if winning_state_id:
            break

    updated_nodes = store.list_proof_nodes(sequent_id)
    return {
        "sequent_id": sequent_id,
        "root_state_id": root_state_id,
        "explored_state_ids": explored_new,
        "pruned_by_witness": pruned_by_witness,
        "winning_state_id": winning_state_id,
        "total_dag_nodes": len(updated_nodes),
        "nodes": updated_nodes,
    }

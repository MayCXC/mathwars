"""Online PUCT MCTS over the Content-Addressed Proof-DAG Join-Semilattice CRDT.

Unifies:
- Content-addressed `state_id = SHA256(sequent_id, parent_id, canonical_op)[:16]`
- Belnap A4 4VL `<1ms` pre-filter: prunes `Refuted (F)` and `Overdetermined (B)` intermediate
  `have` candidates before spending a Lean / `lean-beam` elaboration call
- Policy expansion via Gemini Interactions API (`gemini-helium` / `gemini-4-neon`, or
  deterministic structural tactics when `GEMINI_API_KEY` is unset)
- Value evaluation via Gemini Decisions API (`gemini-decision-2`, 0 output tokens)
- Monotone additive backpropagation (`visits += 1`, `value_sum += v`) up `parent_id`
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any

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


def select_best_leaf(nodes: dict[str, dict[str, Any]], root_id: str) -> dict[str, Any]:
    """Walk the Proof-DAG from `root_id` via PUCT until reaching an expandable node."""
    cur = nodes[root_id]
    visited: set[str] = {root_id}
    while True:
        if (cur.get("verification") or {}).get("verified"):
            return cur
        child_ids = [cid for cid in (cur.get("children_ids") or ()) if cid in nodes and cid not in visited]
        if not child_ids:
            return cur
        # Allow widening at nodes with fewer than 3 explored children
        if len(child_ids) < 3 and cur.get("visits", 0) <= len(child_ids) + 1:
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


def default_offline_candidate_ops(sheet: Sheet) -> list[tuple[list[Any], float]]:
    """Deterministic structural & algebraic candidate Level-2 `@ops` when Gemini is offline."""
    ops: list[tuple[list[Any], float]] = []
    # Check if any cell is Refuted (F) -> try reflective `@invert`
    for c in sheet.cells:
        if c.val4 == "F":
            ops.append((["@invert", c.id], 0.85))
    ops.extend(
        [
            (
                [
                    "@add",
                    {"depth": 0, "role": "goal", "formula": sheet.goal_formula, "rule": "Omega", "tactic": "omega"},
                ],
                0.65,
            ),
            (
                [
                    "@add",
                    {"depth": 0, "role": "goal", "formula": sheet.goal_formula, "rule": "Decide", "tactic": "decide"},
                ],
                0.45,
            ),
            (
                [
                    "@add",
                    {
                        "depth": 0,
                        "role": "goal",
                        "formula": sheet.goal_formula,
                        "rule": "Assumption",
                        "tactic": "assumption",
                    },
                ],
                0.40,
            ),
        ]
    )
    return ops[:4]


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
    pruned_by_4vl: list[dict[str, Any]] = []
    winning_state_id: str | None = None

    for _ in range(max(1, min(6, int(rollouts)))):
        dag_list = store.list_proof_nodes(sequent_id)
        nodes = {n["state_id"]: n for n in dag_list}
        if root_state_id not in nodes:
            break

        leaf = select_best_leaf(nodes, root_state_id)
        if (leaf.get("verification") or {}).get("verified"):
            winning_state_id = leaf["state_id"]
            store.backprop_proof_node(leaf["state_id"], value=1.0)
            break

        sheet = Sheet.from_dict(leaf["sheet"])
        compiled_cur = sheet_to_lean(sheet)

        # Policy proposals: Gemini Interactions API if configured, else offline structural candidates
        candidates: list[tuple[list[Any], float]] = []
        if gemini is not None and gemini.configured:
            try:
                proposals = gemini.propose_mcts_ops(
                    theorem_signature=sequent["theorem_signature"],
                    current_lean_body=compiled_cur.tactic_body,
                    homoiconic_fitch=sheet.to_dict()["homoiconic_fitch"],
                    k=3,
                )
                for p in proposals:
                    candidates.append((parse_level2_op(p["op"]), float(p.get("prior", 0.5))))
            except Exception:
                candidates = default_offline_candidate_ops(sheet)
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

            # Belnap A4 <1ms pre-filter: prune newly added claims that evaluate to `F` or `B`!
            val4_counts = child_sheet.to_dict()["val4_summary"]
            if op[0] == "@add" and (val4_counts.get("F", 0) > 0 or val4_counts.get("B", 0) > 0):
                bad_cell = next((c for c in reversed(child_sheet.cells) if c.val4 in ("F", "B")), None)
                pruned_by_4vl.append(
                    {
                        "op": op,
                        "val4": bad_cell.val4 if bad_cell else "F",
                        "w_pos": bad_cell.w_pos if bad_cell else None,
                        "w_neg": bad_cell.w_neg if bad_cell else None,
                    }
                )
                continue

            compiled = sheet_to_lean(child_sheet)
            ver = verifier.verify(
                theorem_name=sequent["theorem_name"],
                theorem_signature=sequent["theorem_signature"],
                tactic_body=compiled.tactic_body,
                line_to_fitch_id=compiled.line_to_fitch_id,
                allow_sorry=False,
            )
            err_ids = {d.fitch_line_id for d in ver.diagnostics if d.severity == "error" and d.fitch_line_id}
            mark_sheet_kernel_verified(child_sheet, error_fitch_ids=err_ids, full_verified=ver.verified)

            if ver.verified:
                val = 1.0
            elif not ver.kernel_available:
                # Offline local test environment without elan installed: score via Decision 2 / 4VL heuristic
                val = 0.6 if val4_counts.get("F", 0) == 0 and val4_counts.get("B", 0) == 0 else 0.1
            elif any(d.severity == "error" and "unsolved goals" not in d.message for d in ver.diagnostics):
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
        "pruned_by_4vl": pruned_by_4vl,
        "winning_state_id": winning_state_id,
        "total_dag_nodes": len(updated_nodes),
        "nodes": updated_nodes,
    }

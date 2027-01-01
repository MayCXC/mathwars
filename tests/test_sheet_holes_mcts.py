"""Tests for normative MathJSON, lean-beam ProofState, 2x2 (p, r) epistemic lattice + orthogonal error holes, subproof rule generalization, and PUCT MCTS."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from mathwars.lean_kernel import LeanKernelVerifier, VerificationResult
from mathwars.mathjson import (
    eval_mathjson_exact,
    expr_to_mathjson,
    mathjson_to_latex,
    mathjson_to_lean,
    parse_lean_unsolved_goals_to_beam,
)
from mathwars.mcts import run_mcts_search
from mathwars.sheet import (
    extract_active_rules,
    lattice_from_bits,
    lattice_join,
    lean_to_sheet,
    mark_sheet_kernel_verified,
    parse_homoiconic_fitch,
    reduce_sheet,
    sheet_to_lean,
)
from mathwars.store import MathWarsStore


def test_normative_mathjson_parser_and_bigint_rationals() -> None:
    mj = expr_to_mathjson("2 * a * x <= x^2 + a^2")
    assert mj == [
        "LessEqual",
        ["Multiply", 2, "a", "x"],
        ["Add", ["Power", "x", 2], ["Power", "a", 2]],
    ]
    assert r"\le" in mathjson_to_latex(mj)
    assert "≤" in mathjson_to_lean(mj)

    huge = expr_to_mathjson("18476390400000000000000001 + 1")
    assert huge == ["Add", {"num": "18476390400000000000000001"}, 1]
    val = eval_mathjson_exact(huge, {})
    assert val == Fraction(18476390400000000000000002)


def test_lean_beam_proof_state_projection() -> None:
    raw_goals = (
        "unsolved goals\n"
        "case succ\n"
        "k : Nat\n"
        "ih : MathWars.sumOdds k = k * k\n"
        "⊢ MathWars.sumOdds (k + 1) = (k + 1) * (k + 1)"
    )
    ps = parse_lean_unsolved_goals_to_beam(raw_goals)
    assert len(ps["goals"]) == 1
    g = ps["goals"][0]
    assert g["userName"] == "succ"
    assert g["goalPrefix"] == "⊢ "
    assert isinstance(g["target_math_json"], list)
    assert g["target_math_json"][0] == "Equal"
    assert len(g["hyps"]) == 2
    assert g["hyps"][0]["names"] == ["k"]
    assert g["hyps"][0]["type_math_json"] == "NaturalNumbers"


def test_product_2x2_lattice_and_orthogonal_error_holes() -> None:
    # Verify semilattice laws on `(p, r) in 2 x 2`
    assert lattice_from_bits(False, False) == "indeterminate"
    assert lattice_from_bits(True, False) == "proved"
    assert lattice_from_bits(False, True) == "refuted"
    assert lattice_from_bits(True, True) == "contradiction"
    assert lattice_join("proved", "refuted") == "contradiction"
    assert lattice_join("indeterminate", "proved") == "proved"
    assert lattice_join("indeterminate", "refuted") == "refuted"

    sheet = lean_to_sheet(
        "  have h_amgm : 2 * a * b ≤ a * a + b * b := by omega\n"
        "  have h_tight : 3 * a * b ≤ a * a + b * b := by omega\n"
        "  have h_false : a * a + 1 ≤ 0 := by omega",
        theorem_name="t_status",
        theorem_signature="(a b : Int) : 2 * a * b ≤ a * a + b * b",
    )
    claims = [c for c in sheet.cells if c.role == "claim"]
    assert len(claims) == 3

    # 1. Valid universal inequality has `(0, 0) = indeterminate` before Lean check
    assert claims[0].lattice == "indeterminate"
    assert claims[0].counterexample is None
    assert claims[0].witness is not None

    # 2. `3ab <= a^2 + b^2` has exact counterexample `(1, 1)` -> `(0, 1) = refuted` (even though `(0, 0)` satisfies open formula!)
    assert claims[1].lattice == "refuted"
    assert claims[1].counterexample is not None
    assert claims[1].witness is not None

    # 3. Universally false claim (`a^2 + 1 <= 0`) has `(0, 1) = refuted` and no positive witness
    assert claims[2].lattice == "refuted"
    assert claims[2].counterexample is not None
    assert claims[2].witness is None

    # Pointwise `@negate` refuses when a positive witness also exists, explaining ¬I counterexample instantiation
    s_refused = reduce_sheet(sheet, f"(@negate {claims[1].id})")
    assert "counterexample" in s_refused.reflection_log.lower()

    # Pointwise `@negate` succeeds on universally counterexampled claim
    s_negated = reduce_sheet(sheet, f"(@negate {claims[2].id})")
    neg_cell = next(c for c in s_negated.cells if c.id == claims[2].id)
    assert ">" in neg_cell.formula
    assert neg_cell.lattice == "indeterminate"

    # Inside a `¬I` subordinate bar, verifying `False` (`⊥`) reaches `(1, 1) = contradiction`!
    contra_sheet = lean_to_sheet(
        "  intro hnq\n  intro hp\n  have hq : Q := by exact hpq hp\n  exact hnq hq",
        theorem_name="t_contra",
        theorem_signature="{P Q : Prop} (hpq : P → Q) : ¬Q → ¬P",
    )
    mark_sheet_kernel_verified(contra_sheet, full_verified=True)
    bot_goal = next(c for c in contra_sheet.cells if c.role == "goal")
    assert bot_goal.lattice == "contradiction"

    # Multi-row `@plot` toggle updates figure series projection cleanly
    s_plotted = reduce_sheet(sheet, ["@plot", [claims[0].id, claims[1].id], True])
    plotted_ids = {s["cell_id"] for s in s_plotted.to_dict()["plot_specs"]["series"]}
    assert claims[0].id in plotted_ids and claims[1].id in plotted_ids


def test_fitch_subordinate_scope_visibility_and_subproof_rule_extraction() -> None:
    fitch_src = (
        " 1 | [a : Int ∈ -4..4]                        [Flagged]\n"
        " 2 | | h_sub : a > 0                          [Hypothesis]\n"
        " 3 | | h_pos : a ≥ 1                          [Have h_sub]\n"
        " 4 | h_leak_false : a ≥ 1                     [Reit h_pos]\n"
        " 5 | h_leak_true : a = a                      [Reit h_pos]\n"
    )
    sheet = parse_homoiconic_fitch(fitch_src, theorem_name="t_scope", theorem_signature="(a : Int) : a = a")
    assert sheet.cells[2].scope_error == ""
    # Row 4 leaks `a >= 1` outside `a > 0`: both an `error_hole` citation AND `refuted` at `a = -4`!
    assert "Discharged subordinate proof" in sheet.cells[3].scope_error
    assert sheet.cells[3].hole_kind == "error_hole"
    assert sheet.cells[3].lattice == "refuted"
    # Row 5 cites discharged `h_pos` for `a = a`: `error_hole` syntax while proposition stays `indeterminate`!
    assert "Discharged subordinate proof" in sheet.cells[4].scope_error
    assert sheet.cells[4].hole_kind == "error_hole"
    assert sheet.cells[4].lattice == "indeterminate"
    rules = extract_active_rules(sheet)
    assert any(r.get("from_subproof") for r in rules)
    compiled = sheet_to_lean(sheet)
    assert "intro h_sub" in compiled.tactic_body


def test_proof_dag_crdt_and_puct_mcts(tmp_path: Path) -> None:
    class _FastVerifier(LeanKernelVerifier):
        def __init__(self) -> None:
            super().__init__(lean_env_dir=tmp_path, timeout_s=2.0)

        def verify(
            self, *, theorem_name: str, theorem_signature: str, tactic_body: str, **kwargs
        ) -> VerificationResult:
            ok = "omega" in tactic_body
            return VerificationResult(
                verified=ok,
                kernel_available=True,
                elapsed_ms=1,
                axioms=("propext",),
                constructive=True,
                proof_state={"goals": []},
            )

    store = MathWarsStore(backend="sqlite", sqlite_path=tmp_path / "dag.db", embedding_dim=64)
    seq = store.get_sequent("alg_am_gm_int")
    assert seq is not None
    res = run_mcts_search(
        sequent=seq,
        root_state_id=seq["root_state_id"],
        store=store,
        verifier=_FastVerifier(),
        gemini=None,
        rollouts=2,
    )
    assert res["total_dag_nodes"] >= 2
    assert res["winning_state_id"] is not None
    root_after = store.get_proof_node(seq["root_state_id"])
    assert root_after is not None and root_after["visits"] >= 1


def test_multiline_have_folding_and_cvrdt_sheet_lattice_join(tmp_path: Path) -> None:
    from mathwars.sheet import merge_sheet_lattice

    sheet = lean_to_sheet(
        "have h_sq : 0 ≤ (a - b) * (a - b) := by\n  exact MathWars.int_sq_nonneg (a - b)\nexact MathWars.int_am_gm a b",
        theorem_name="sequent_am_gm",
        theorem_signature="(a b : Int) : 2 * a * b ≤ a * a + b * b",
    )
    claims = [c for c in sheet.cells if c.role == "claim"]
    assert len(claims) == 1
    assert claims[0].label == "h_sq"
    assert claims[0].tactic == "exact MathWars.int_sq_nonneg (a - b)"

    # Componentwise `(p1 | p2, r1 | r2)` join across two Proof-DAG upserts at the same `state_id`
    s_proved = sheet.to_dict()
    for c in s_proved["cells"]:
        if c["label"] == "h_sq":
            c["hole_kind"] = "filled"
            c["proved_bit"] = True
            c["refuted_bit"] = False
    s_refuted = sheet.to_dict()
    for c in s_refuted["cells"]:
        if c["label"] == "h_sq":
            c["hole_kind"] = "filled"
            c["proved_bit"] = False
            c["refuted_bit"] = True
            c["counterexample"] = {"a": "0", "b": "0"}
    joined = merge_sheet_lattice(s_proved, s_refuted)
    h_sq_joined = next(c for c in joined["cells"] if c["label"] == "h_sq")
    assert h_sq_joined["proved_bit"] is True
    assert h_sq_joined["refuted_bit"] is True
    assert h_sq_joined["lattice"] == "contradiction"
    assert h_sq_joined["counterexample"] == {"a": "0", "b": "0"}

    # Refuted closed subproofs must NOT be exported as reusable rules ("eat itself" validity guard)
    bad_subproof = parse_homoiconic_fitch(
        " 1 | [a : Int ∈ -4..4]                        [Flagged]\n"
        " 2 | | h_sub : a >= 0                         [Hypothesis]\n"
        " 3 | | h_bad : a > 2                          [Have h_sub]\n"
        " 4 | goal : a = a                             [?]\n",
        theorem_name="t_bad_sub",
        theorem_signature="(a : Int) : a = a",
    )
    assert bad_subproof.cells[2].lattice == "refuted"
    assert not any(r.get("from_subproof") for r in extract_active_rules(bad_subproof))


def test_beam_run_at_contract_col0_tactics_and_mcts_handle_lifecycle(tmp_path: Path) -> None:
    import json

    from mathwars.lean_kernel import (
        KernelDiagnostic,
        LeanKernelVerifier,
        VerificationResult,
        _normalize_tactic_seq_col0,
    )

    # 1. Column-0 tactic sequence normalization preserves nested `have ... := by` indentation
    col0 = _normalize_tactic_seq_col0(
        "  have h_sq : 0 ≤ (a - b) * (a - b) := by\n    exact MathWars.int_sq_nonneg (a - b)\n  exact MathWars.int_am_gm a b\n"
    )
    assert col0.splitlines() == [
        "have h_sq : 0 ≤ (a - b) * (a - b) := by",
        "  exact MathWars.int_sq_nonneg (a - b)",
        "exact MathWars.int_am_gm a b",
    ]

    # 2. `Beam/Output.lean` `runAtResultJson` decoding + `documentVersionMismatch` resync signal
    v = LeanKernelVerifier(lean_env_dir=tmp_path, max_cached_handles=8)
    mismatch_json = json.dumps(
        {
            "ok": False,
            "error": {
                "code": "contentModified",
                "message": "version mismatch",
                "data": {"reason": "documentVersionMismatch", "expected_version": 1, "accepted_version": 2},
            },
        }
    )
    res_none, needs_resync = v._decode_run_at_payload(
        stdout_text=mismatch_json, rel_path="MathWarsLib/Sequents/t.lean", elapsed_ms=3
    )
    assert res_none is None and needs_resync is True

    run_ok_json = json.dumps(
        {
            "ok": True,
            "result": {
                "success": True,
                "messages": [{"severity": "information", "text": "Try this: exact MathWars.int_am_gm a b"}],
                "traces": [],
                "proof_state": {
                    "goals": [
                        {
                            "user_name": "main",
                            "goal_prefix": "⊢ ",
                            "target": "2 * a * b ≤ a * a + b * b",
                            "hyps": [{"names": ["a", "b"], "type": "Int"}],
                        }
                    ]
                },
                "next_handle": {"workspaceId": "w1", "epoch": 1, "session": "s1", "raw": {"id": 7}},
            },
        }
    )
    decoded, needs_resync2 = v._decode_run_at_payload(
        stdout_text=run_ok_json, rel_path="MathWarsLib/Sequents/t.lean", elapsed_ms=12
    )
    assert decoded is not None and not needs_resync2
    assert decoded.verified is False  # open goal still present
    assert decoded.try_this == ("exact MathWars.int_am_gm a b",)
    assert decoded.beam_handle is not None
    # Process-epoch handles must NOT leak into durable Firestore `to_dict()` payloads
    assert "beam_handle" not in decoded.to_dict()

    # 3. Multi-step MCTS handle chaining (`run-at-handle` -> `run-with` -> `release` -> `verify` on solve)
    released: list[dict] = []
    commit_verifies: list[str] = []
    parent_handles_seen: list[dict | None] = []

    class _BeamMctsVerifier(LeanKernelVerifier):
        def __init__(self) -> None:
            super().__init__(lean_env_dir=tmp_path, max_cached_handles=8)

        def release_beam_handle(self, beam_handle: dict | None) -> bool:
            if beam_handle:
                released.append(beam_handle)
            return True

        def beam_branch_probe(
            self,
            *,
            theorem_name: str,
            theorem_signature: str,
            prefix_tactic_body: str,
            candidate_tactic: str,
            parent_handle: dict | None = None,
            linear: bool = False,
            allow_sorry: bool = False,
        ) -> VerificationResult:
            parent_handles_seen.append(parent_handle)
            if "int_sq_nonneg" in candidate_tactic and "int_am_gm" not in candidate_tactic:
                return VerificationResult(
                    verified=False,
                    kernel_available=True,
                    elapsed_ms=5,
                    goal_summary="a b : Int, h_sq : 0 ≤ (a - b) * (a - b)\n⊢ 2 * a * b ≤ a * a + b * b",
                    proof_state={"goals": [{"target": "2 * a * b ≤ a * a + b * b", "hyps": []}]},
                    beam_handle={"rel_path": "MathWarsLib/Sequents/t.lean", "handle": {"step": 1}},
                )
            if "omega" in candidate_tactic:
                return VerificationResult(
                    verified=True,
                    kernel_available=True,
                    elapsed_ms=6,
                    proof_state={"goals": []},
                    beam_handle={"rel_path": "MathWarsLib/Sequents/t.lean", "handle": {"step": 2}},
                )
            return VerificationResult(
                verified=False,
                kernel_available=True,
                elapsed_ms=4,
                diagnostics=(KernelDiagnostic(line=1, col=1, severity="error", message="tactic failed"),),
                proof_state={"goals": []},
                error_reason="tactic failed",
            )

        def verify(
            self, *, theorem_name: str, theorem_signature: str, tactic_body: str, **kwargs
        ) -> VerificationResult:
            commit_verifies.append(tactic_body)
            return VerificationResult(
                verified=True,
                kernel_available=True,
                elapsed_ms=9,
                axioms=("propext",),
                constructive=True,
                proof_state={"goals": []},
            )

    class _TwoStepPolicyGemini:
        configured = True
        scored_open = 0

        def propose_mcts_ops(self, *, current_lean_body: str, **kwargs) -> list[dict]:
            if "int_sq_nonneg" not in current_lean_body:
                return [
                    {
                        "op": '(@add claim "0 <= (a - b) * (a - b)" Have "exact MathWars.int_sq_nonneg (a - b)")',
                        "prior": 0.9,
                    }
                ]
            return [{"op": '(@edit goal {"rule": "Omega", "tactic": "omega"})', "prior": 0.95}]

        def score_open_state_value(self, **kwargs) -> float:
            self.scored_open += 1
            return 0.82

    store = MathWarsStore(backend="sqlite", sqlite_path=tmp_path / "beam_mcts.db", embedding_dim=64)
    seq = store.get_sequent("alg_am_gm_int")
    assert seq is not None
    gem = _TwoStepPolicyGemini()
    ver_inst = _BeamMctsVerifier()

    out = run_mcts_search(
        sequent=seq,
        root_state_id=seq["root_state_id"],
        store=store,
        verifier=ver_inst,
        gemini=gem,
        rollouts=2,
    )
    # Rollout 1 added an intermediate `have` step: scored via Decisions API (not penalized 0.15!), CommitCheck NOT touched yet
    assert gem.scored_open == 1
    # Rollout 2 continued from Rollout 1's preserved `ProofSnapshot` handle (`step: 1`), solved the goal, confirmed on CommitCheck once, and released step-2 handle!
    assert any(h is not None and h.get("handle") == {"step": 1} for h in parent_handles_seen)
    assert len(commit_verifies) == 1
    assert out["winning_state_id"] is not None
    assert len(released) >= 1

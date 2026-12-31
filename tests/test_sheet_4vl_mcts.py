"""Tests for normative MathJSON, lean-beam ProofState, Belnap A4 4VL, Reflective @ops, and PUCT MCTS."""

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
    lean_to_sheet,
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

    # Arbitrary-precision integer beyond 53-bit IEEE-754 float uses `{"num": "..."}`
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


def test_belnap_a4_four_valued_logic_and_reflective_invert() -> None:
    sheet = lean_to_sheet(
        "  have h_amgm : 2 * a * b ≤ a * a + b * b := by omega\n"
        "  have h_indep : 3 * a * b ≤ a * a + b * b := by omega\n"
        "  have h_false : a * a + 1 ≤ 0 := by omega",
        theorem_name="t_4vl",
        theorem_signature="(a b : Int) : 2 * a * b ≤ a * a + b * b",
    )
    claims = [c for c in sheet.cells if c.role == "claim"]
    assert len(claims) == 3

    # 1. `2ab <= a^2 + b^2`: unfalsified on grid, awaiting Lean kernel -> `N` (Underdetermined)
    assert claims[0].val4 == "N"
    assert claims[0].w_neg is None

    # 2. `3ab <= a^2 + b^2`: holds at (0,0), fails at (1,1) -> `B` (Overdetermined / independent of Γ)
    assert claims[1].val4 == "B"
    assert claims[1].w_pos is not None and claims[1].w_neg is not None

    # 3. `a^2 + 1 <= 0`: fails everywhere on Z -> `F` (Refuted)
    assert claims[2].val4 == "F"
    assert claims[2].w_pos is None and claims[2].w_neg is not None

    # Reflective `(@invert ...)` MUST refuse on `B` (`Overdetermined`) so we don't flip to another unprovable claim!
    s_refused = reduce_sheet(sheet, f"(@invert {claims[1].id})")
    assert "Cannot invert Overdetermined (B)" in s_refused.reflection_log

    # Reflective `(@invert ...)` succeeds on `F` (`Refuted`), flipping `<=` to `>` (`N` candidate)!
    s_inverted = reduce_sheet(sheet, f"(@invert {claims[2].id})")
    inv_cell = next(c for c in s_inverted.cells if c.id == claims[2].id)
    assert ">" in inv_cell.formula
    assert inv_cell.val4 == "N"


def test_fitch_subordinate_scope_citation_visibility_and_homoiconic_roundtrip() -> None:
    fitch_src = (
        " 1 | [a : Int ∈ -4..4]                        [Flagged]\n"
        " 2 | | h_sub : a > 0                          [Hypothesis]\n"
        " 3 | | h_pos : a ≥ 1                          [Have h_sub]\n"
        " 4 | h_leak : a ≥ 1                           [Reit h_pos]\n"
    )
    sheet = parse_homoiconic_fitch(fitch_src, theorem_name="t_scope", theorem_signature="(a : Int) : a = a")
    # Row 3 legitimately cites `h_sub` inside the open subordinate proof bar
    assert sheet.cells[2].scope_error == ""
    # Row 4 illegally cites `h_pos` after closing the subordinate proof bar!
    assert "Discharged subordinate proof" in sheet.cells[3].scope_error
    compiled = sheet_to_lean(sheet)
    assert "intro h_sub" in compiled.tactic_body


def test_proof_dag_crdt_and_puct_mcts(tmp_path: Path) -> None:
    class _FastVerifier(LeanKernelVerifier):
        def __init__(self) -> None:
            super().__init__(lean_env_dir=tmp_path, timeout_s=2.0, use_bwrap=False)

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

"""Tests for bidirectional Fitch <-> Lean 4 compilation, parsing, LaTeX formatting, and canonical dedup."""

from __future__ import annotations

from mathwars.fitch import (
    FitchLine,
    FitchScope,
    canonicalize_proof,
    compute_proof_metrics,
    fitch_to_lean,
    lean_expr_to_latex,
    lean_to_fitch,
)


def test_fitch_to_lean_nested_subproof_and_source_map() -> None:
    root = FitchScope(
        id="s_root",
        kind="root",
        assumptions=[
            FitchLine(id="p0", label="hpq", formula="P → Q", rule="Premise", kind="premise"),
            FitchLine(id="p1", label="hqr", formula="Q → R", rule="Premise", kind="premise"),
        ],
        items=[
            FitchScope(
                id="s_sub",
                kind="subproof",
                assumptions=[FitchLine(id="a1", label="hp", formula="P", rule="Assume", kind="assumption")],
                items=[
                    FitchLine(id="l1", label="hq", formula="Q", rule="→E", refs=["hpq", "hp"], kind="step"),
                    FitchLine(id="l2", formula="R", rule="→E", refs=["hqr", "hq"], kind="goal"),
                ],
            )
        ],
    )
    compiled = fitch_to_lean(root)
    assert "intro hp" in compiled.tactic_body
    assert "have hq : Q := by exact hpq hp" in compiled.tactic_body
    assert "exact hqr hq" in compiled.tactic_body
    # Source map ties every Lean line back to its Fitch line ID
    assert set(compiled.line_to_fitch_id.values()) == {"a1", "l1", "l2"}


def test_fitch_calc_and_induction_compilation() -> None:
    root = FitchScope(
        id="s_root",
        kind="root",
        items=[
            FitchScope(
                id="s_zero",
                kind="induction_zero",
                split_expr="n",
                items=[FitchLine(id="z0", formula="0 = 0", rule="rfl", kind="goal")],
            ),
            FitchScope(
                id="s_succ",
                kind="induction_succ",
                assumptions=[
                    FitchLine(id="ak", label="k", formula="k : Nat", rule="Assume", kind="assumption"),
                    FitchLine(id="aih", label="ih", formula="IH", rule="Assume", kind="assumption"),
                ],
                items=[
                    FitchLine(
                        id="c1",
                        formula="2 * sumTo (k + 1) = 2 * sumTo k + 2 * (k + 1)",
                        rule="Calc",
                        tactic="omega",
                        kind="calc",
                    ),
                    FitchLine(id="c2", formula="= (k + 1) * (k + 2)", rule="Calc", tactic="omega", kind="calc"),
                ],
            ),
        ],
    )
    compiled = fitch_to_lean(root)
    assert "induction n with" in compiled.tactic_body
    assert "| zero =>" in compiled.tactic_body
    assert "| succ k ih =>" in compiled.tactic_body
    assert "calc" in compiled.tactic_body


def test_lean_to_fitch_roundtrip_and_latex() -> None:
    lean_body = "  intro hnq\n  intro hp\n  have hq : Q := by exact hpq hp\n  exact hnq hq"
    tree = lean_to_fitch(lean_body, theorem_signature="{P Q : Prop} (hpq : P → Q) : ¬Q → ¬P")
    assert len(tree.assumptions) == 1
    assert tree.assumptions[0].label == "hpq"
    # Nested intro creates nested subproof scopes
    assert isinstance(tree.items[0], FitchScope)
    assert tree.items[0].kind == "subproof"
    assert r"\to" in lean_expr_to_latex("P → Q")
    assert r"\mathbb{Z}" in lean_expr_to_latex("∀ a : Int, a^2 ≥ 0")


def test_canonicalize_proof_alpha_renaming_equivalence() -> None:
    p1 = """
    -- Human variable names
    intro hp
    have hq : Q := by exact hpq hp
    exact hqr hq
    """
    p2 = """
    intro my_premise
    have intermediate_q : Q := by exact hpq my_premise
    exact hqr intermediate_q
    """
    s1, h1 = canonicalize_proof(p1)
    s2, h2 = canonicalize_proof(p2)
    assert s1 == s2
    assert h1 == h2

    tree = lean_to_fitch(p1, theorem_signature="{P Q R : Prop} (hpq : P → Q) (hqr : Q → R) : P → R")
    metrics = compute_proof_metrics(p1, tree, ["propext", "Quot.sound"])
    assert metrics["constructive"] is True
    assert metrics["fitch_depth"] >= 2
    assert metrics["sledgehammer_ratio"] == 0.0

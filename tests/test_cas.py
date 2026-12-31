"""Tests for Explanaria + SymPy Algebra Engine (MathJSON pods, exact 4VL witnesses, plot series)."""

from __future__ import annotations

import pytest
from mathwars.cas import evaluate_algebra_repl


def test_symbolic_identity_and_mathjson_pods() -> None:
    res = evaluate_algebra_repl("x^2 - a^2 = (x - a)*(x + a)", params={"a": 2.0})
    titles = [p["title"] for p in res["pods"]]
    assert "Symbolic Identity" in titles
    assert res["val4"] == "T"
    assert res["counterexample"] is None
    assert len(res["plot"]["series"]) == 2
    assert isinstance(res["plot"]["series"][0]["math_json"], list)
    assert len(res["plot"]["series"][0]["points"]) > 100


def test_exact_4vl_witness_discovery_for_tightened_am_gm() -> None:
    res = evaluate_algebra_repl("3*a*b <= a^2 + b^2")
    ce = res["counterexample"]
    assert ce is not None
    assert ce["lhs"] > ce["rhs"]
    # True at (0, 0) and False at (1, 1) -> Overdetermined (B) relative to unconstrained Z^2
    assert res["val4"] == "B"
    assert res["w_pos"] is not None
    assert res["w_neg"] is not None

    # Universally false inequality over R/Z: x^2 + 1 <= 0 -> Refuted (F)!
    res_f = evaluate_algebra_repl("x^2 + 1 <= 0")
    assert res_f["val4"] == "F"
    assert res_f["w_pos"] is None
    assert res_f["w_neg"] is not None


def test_expression_derivative_roots_and_safety_guard() -> None:
    res = evaluate_algebra_repl("x^2 - 4")
    titles = [p["title"] for p in res["pods"]]
    assert "Factored" in titles
    assert "Roots (x)" in titles
    assert "d/dx" in titles

    with pytest.raises(ValueError):
        evaluate_algebra_repl("__import__('os').system('id')")

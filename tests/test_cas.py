"""Tests for Applied Algebra & Exploration REPL (SymPy pods, counterexamples, and plot sampling)."""

from __future__ import annotations

import pytest
from mathwars.cas import evaluate_algebra_repl


def test_symbolic_identity_and_factoring_pods() -> None:
    res = evaluate_algebra_repl("x^2 - a^2 = (x - a)*(x + a)", params={"a": 2.0})
    titles = [p["title"] for p in res["pods"]]
    assert "Identity Check" in titles
    assert res["counterexample"] is None
    assert len(res["plot"]["series"]) == 2
    assert len(res["plot"]["series"][0]["points"]) > 100


def test_counterexample_discovery_for_tightened_am_gm() -> None:
    res = evaluate_algebra_repl("3*a*b <= a^2 + b^2")
    ce = res["counterexample"]
    assert ce is not None
    assert ce["lhs"] > ce["rhs"]
    assert any(p["title"] == "Counterexample Found" for p in res["pods"])


def test_expression_derivative_roots_and_safety_guard() -> None:
    res = evaluate_algebra_repl("x^2 - 4")
    titles = [p["title"] for p in res["pods"]]
    assert "Factored" in titles
    assert "Roots (x)" in titles
    assert "d/dx" in titles

    with pytest.raises(ValueError):
        evaluate_algebra_repl("__import__('os').system('id')")

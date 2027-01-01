"""Symbolic algebra and exact rational witness/counterexample engine over normative MathJSON."""

from __future__ import annotations

import itertools
import math
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

import sympy as sp

from .mathjson import (
    MathJson,
    UndecidableTermError,
    eval_mathjson_exact,
    expr_to_mathjson,
    mathjson_to_lean,
    mathjson_to_sympy,
    sympy_to_mathjson,
    unwrap_mathjson,
)

_ALLOWED_SYMBOLS: dict[str, sp.Symbol] = {
    "x": sp.Symbol("x", real=True),
    "y": sp.Symbol("y", real=True),
    "z": sp.Symbol("z", real=True),
    "a": sp.Symbol("a", real=True),
    "b": sp.Symbol("b", real=True),
    "c": sp.Symbol("c", real=True),
    "k": sp.Symbol("k", real=True),
    "m": sp.Symbol("m", real=True),
    "n": sp.Symbol("n", real=True),
    "t": sp.Symbol("t", real=True),
}

_REL_HEAD_TO_OP: dict[str, str] = {
    "Equal": "=",
    "NotEqual": "!=",
    "LessEqual": "<=",
    "Less": "<",
    "GreaterEqual": ">=",
    "Greater": ">",
}


def _safe_parse_ast(expr_str: str) -> tuple[MathJson, sp.Expr]:
    """Parse an algebraic expression via recursive-descent `expr_to_mathjson` -> `mathjson_to_sympy` (zero `eval`)."""
    text = (expr_str or "").strip()
    if not text or len(text) > 300:
        raise ValueError("Expression must be 1..300 characters")
    ast = expr_to_mathjson(text)
    return ast, mathjson_to_sympy(ast, _ALLOWED_SYMBOLS)


def _rel_head(op: str) -> str:
    return {
        "=": "Equal",
        "==": "Equal",
        "!=": "NotEqual",
        "<=": "LessEqual",
        "<": "Less",
        ">=": "GreaterEqual",
        ">": "Greater",
    }[op]


def evaluate_algebra_repl(
    expression: str,
    *,
    params: Mapping[str, float] | None = None,
    x_min: float = -8.0,
    x_max: float = 8.0,
    samples: int = 240,
) -> dict[str, Any]:
    """Compute symbolic MathJSON pods, exact rational witness/counterexample probe, and curve samples."""
    raw = (expression or "").strip()
    if not raw or len(raw) > 300:
        raise ValueError("Expression must be 1..300 characters")

    param_map: dict[sp.Symbol, float] = {}
    for k, v in (params or {}).items():
        if k in _ALLOWED_SYMBOLS:
            param_map[_ALLOWED_SYMBOLS[k]] = float(v)

    parsed_ast = expr_to_mathjson(raw)
    core_ast, _ = unwrap_mathjson(parsed_ast)
    op: str | None = None
    lhs_raw_ast: MathJson = parsed_ast
    rhs_raw_ast: MathJson | None = None
    if isinstance(core_ast, list) and len(core_ast) == 3 and str(core_ast[0]) in _REL_HEAD_TO_OP:
        op = _REL_HEAD_TO_OP[str(core_ast[0])]
        lhs_raw_ast = core_ast[1]
        rhs_raw_ast = core_ast[2]

    pods: list[dict[str, Any]] = []
    plot_series: list[dict[str, Any]] = []
    counterexample: dict[str, Any] | None = None
    proved_bit = False
    refuted_bit = False
    witness: dict[str, str] | None = None
    counterexample_witness: dict[str, str] | None = None
    suggested_lean_step: str = ""

    if op is not None and rhs_raw_ast is not None:
        lhs = mathjson_to_sympy(lhs_raw_ast, _ALLOWED_SYMBOLS)
        rhs = mathjson_to_sympy(rhs_raw_ast, _ALLOWED_SYMBOLS)
        lhs_s = mathjson_to_lean(lhs_raw_ast)
        rhs_s = mathjson_to_lean(rhs_raw_ast)
        lhs_mj = sympy_to_mathjson(lhs)
        rhs_mj = sympy_to_mathjson(rhs)
        rel_mj: MathJson = [_rel_head(op), lhs_mj, rhs_mj]

        diff = sp.simplify(lhs - rhs)
        diff_expanded = sp.expand(lhs - rhs)
        diff_factored = sp.factor(diff_expanded)
        free_syms = sorted(list((lhs - rhs).free_symbols), key=lambda s: s.name)

        pods.append(
            {
                "title": "Input",
                "math_json": rel_mj,
                "latex": f"{sp.latex(lhs)} {_op_latex(op)} {sp.latex(rhs)}",
                "text": raw,
            }
        )
        pods.append(
            {
                "title": "Difference (LHS - RHS)",
                "math_json": sympy_to_mathjson(diff_expanded),
                "latex": sp.latex(diff_expanded),
                "text": str(diff_expanded),
            }
        )
        if diff_factored != diff_expanded:
            pods.append(
                {
                    "title": "Factored Difference",
                    "math_json": sympy_to_mathjson(diff_factored),
                    "latex": sp.latex(diff_factored),
                    "text": str(diff_factored),
                }
            )

        witness, counterexample_witness, counterexample = _probe_relation_exact(rel_mj, lhs, rhs, free_syms)
        refuted_bit = counterexample_witness is not None

        if op in ("=", "==") and diff == 0:
            proved_bit = True
            pods.append(
                {
                    "title": "Symbolic Identity",
                    "math_json": ["Equal", sympy_to_mathjson(diff_expanded), 0],
                    "latex": r"\mathrm{LHS} - \mathrm{RHS} = 0",
                    "text": "Identity holds algebraically",
                }
            )
            suggested_lean_step = f"have h_id : {lhs_s} = {rhs_s} := by first | omega | grind"
        elif op in ("=", "=="):
            sols = _safe_solve(diff, free_syms)
            if sols is not None:
                pods.append(
                    {
                        "title": "Roots / Solutions",
                        "math_json": sympy_to_mathjson(sols),
                        "latex": sp.latex(sols),
                        "text": str(sols),
                    }
                )
        elif counterexample is None:
            suggested_lean_step = f"have h_ineq : {lhs_s} {_op_lean(op)} {rhs_s} := by first | omega | grind"

        if counterexample is not None:
            ce_str = ", ".join(f"{k}={v}" for k, v in counterexample["assignment"].items())
            pods.append(
                {
                    "title": "Counterexample",
                    "math_json": ["NotEqual", counterexample["lhs"], counterexample["rhs"]]
                    if op in ("=", "==")
                    else [_rel_head(op), counterexample["lhs"], counterexample["rhs"]],
                    "latex": (
                        rf"\mathrm{{Fails\ at\ }} {ce_str}\; "
                        rf"(\mathrm{{LHS}}={counterexample['lhs']}, \mathrm{{RHS}}={counterexample['rhs']})"
                    ),
                    "text": f"Fails at {ce_str} (LHS={counterexample['lhs']}, RHS={counterexample['rhs']})",
                }
            )

        x_sym = _ALLOWED_SYMBOLS["x"]
        plot_var = x_sym if x_sym in free_syms else (free_syms[0] if free_syms else x_sym)
        plot_series.append(_sample_curve("LHS", lhs, lhs_mj, param_map, plot_var, x_min, x_max, samples, "#2563eb"))
        plot_series.append(_sample_curve("RHS", rhs, rhs_mj, param_map, plot_var, x_min, x_max, samples, "#c2410c"))
        all_syms = sorted(list(lhs.free_symbols | rhs.free_symbols), key=lambda z: z.name)
    else:
        _, expr = _safe_parse_ast(raw)
        expr_mj = sympy_to_mathjson(expr)
        simp = sp.simplify(expr)
        expd = sp.expand(expr)
        fact = sp.factor(expd)
        free_syms = sorted(list(expr.free_symbols), key=lambda s: s.name)

        pods.append({"title": "Input", "math_json": expr_mj, "latex": sp.latex(expr), "text": str(expr)})
        if simp != expr:
            pods.append(
                {
                    "title": "Simplified",
                    "math_json": sympy_to_mathjson(simp),
                    "latex": sp.latex(simp),
                    "text": str(simp),
                }
            )
        if expd != expr and expd != simp:
            pods.append(
                {"title": "Expanded", "math_json": sympy_to_mathjson(expd), "latex": sp.latex(expd), "text": str(expd)}
            )
        if fact != expr and fact != expd:
            pods.append(
                {"title": "Factored", "math_json": sympy_to_mathjson(fact), "latex": sp.latex(fact), "text": str(fact)}
            )
            suggested_lean_step = f"{expr} = {fact}"
        elif expd != expr:
            suggested_lean_step = f"{expr} = {expd}"

        if free_syms:
            primary = _ALLOWED_SYMBOLS["x"] if _ALLOWED_SYMBOLS["x"] in free_syms else free_syms[0]
            deriv = sp.diff(expr, primary)
            if deriv != 0:
                pods.append(
                    {
                        "title": f"d/d{primary.name}",
                        "math_json": sympy_to_mathjson(deriv),
                        "latex": sp.latex(deriv),
                        "text": str(deriv),
                    }
                )
            sols = _safe_solve(expr, [primary])
            if sols is not None:
                pods.append(
                    {
                        "title": f"Roots ({primary.name})",
                        "math_json": sympy_to_mathjson(sols),
                        "latex": sp.latex(sols),
                        "text": str(sols),
                    }
                )
            plot_series.append(_sample_curve(raw, expr, expr_mj, param_map, primary, x_min, x_max, samples, "#2563eb"))
        else:
            pods.append(
                {
                    "title": "Exact Value",
                    "math_json": sympy_to_mathjson(simp),
                    "latex": sp.latex(simp),
                    "text": str(simp),
                }
            )
        all_syms = free_syms
    primary_var_name = "x" if any(s.name == "x" for s in all_syms) else (all_syms[0].name if all_syms else "x")
    slider_vars = [s.name for s in all_syms if s.name not in (primary_var_name, "y")]

    from .sheet import lattice_from_bits

    return {
        "expression": raw,
        "math_json": expr_to_mathjson(raw),
        "lattice": lattice_from_bits(proved_bit, refuted_bit),
        "witness": witness,
        "counterexample_witness": counterexample_witness,
        "pods": pods,
        "counterexample": counterexample,
        "suggested_lean_step": suggested_lean_step,
        "primary_var": primary_var_name,
        "slider_vars": slider_vars[:4],
        "plot": {
            "primary_var": primary_var_name,
            "x_min": x_min,
            "x_max": x_max,
            "series": plot_series,
        },
    }


def _op_latex(op: str) -> str:
    return {"<=": r"\le", ">=": r"\ge", "!=": r"\ne", "==": "=", "=": "=", "<": "<", ">": ">"}.get(op, op)


def _op_lean(op: str) -> str:
    return {"<=": "≤", ">=": "≥", "!=": "≠", "==": "=", "=": "=", "<": "<", ">": ">"}.get(op, op)


def _safe_solve(expr: sp.Expr, syms: list[sp.Symbol]) -> Any:
    if not syms:
        return None
    try:
        sols = sp.solve(expr, syms[0])
        if isinstance(sols, list) and len(sols) <= 6:
            return sols
    except Exception:
        return None
    return None


def _fmt_num(f: Fraction) -> int | float:
    return int(f) if f.denominator == 1 else round(float(f), 6)


def _probe_relation_exact(
    rel_mj: MathJson,
    lhs: sp.Expr,
    rhs: sp.Expr,
    free_syms: list[sp.Symbol],
) -> tuple[dict[str, str] | None, dict[str, str] | None, dict[str, Any] | None]:
    """Exact rational domain sweep returning `(witness, counterexample_witness, counterexample_detail)`."""
    if not free_syms or len(free_syms) > 3:
        return None, None, None
    grid = (
        Fraction(0),
        Fraction(1),
        Fraction(-1),
        Fraction(2),
        Fraction(-2),
        Fraction(3),
        Fraction(-3),
        Fraction(1, 2),
        Fraction(-1, 2),
        Fraction(5),
    )
    lhs_mj = sympy_to_mathjson(lhs)
    rhs_mj = sympy_to_mathjson(rhs)
    w_pos: dict[str, str] | None = None
    w_neg: dict[str, str] | None = None
    ce_payload: dict[str, Any] | None = None

    for vals in itertools.product(grid, repeat=len(free_syms)):
        env: dict[str, Fraction | bool] = {s.name: v for s, v in zip(free_syms, vals)}
        try:
            holds = eval_mathjson_exact(rel_mj, env)
            lv = eval_mathjson_exact(lhs_mj, env)
            rv = eval_mathjson_exact(rhs_mj, env)
        except UndecidableTermError:
            continue
        if not isinstance(holds, bool) or isinstance(lv, bool) or isinstance(rv, bool):
            continue
        witness_s = {
            s.name: (str(int(v)) if v.denominator == 1 else f"{v.numerator}/{v.denominator}")
            for s, v in zip(free_syms, vals)
        }
        if holds and w_pos is None:
            w_pos = witness_s
        elif (not holds) and w_neg is None:
            w_neg = witness_s
            ce_payload = {
                "assignment": {s.name: _fmt_num(v) for s, v in zip(free_syms, vals)},
                "lhs": _fmt_num(lv),
                "rhs": _fmt_num(rv),
            }
        if w_pos is not None and w_neg is not None:
            break

    return w_pos, w_neg, ce_payload


def _sample_curve(
    label: str,
    raw_expr: sp.Expr,
    expr_mj: MathJson,
    param_map: Mapping[sp.Symbol, float],
    var: sp.Symbol,
    x_min: float,
    x_max: float,
    samples: int,
    color: str,
) -> dict[str, Any]:
    points: list[list[float] | None] = []
    n = max(32, min(600, int(samples)))
    expr = raw_expr.subs(param_map)
    if len(expr.free_symbols - {var}) > 0:
        expr = expr.subs({s: 1.0 for s in (expr.free_symbols - {var})})
    try:
        fn = sp.lambdify(var, expr, modules=["math"])
    except Exception:
        return {"label": label, "color": color, "math_json": expr_mj, "points": []}
    step = (x_max - x_min) / max(1, n - 1)
    for i in range(n):
        xv = x_min + i * step
        try:
            yv = float(fn(xv))
            if math.isfinite(yv) and abs(yv) <= 1e4:
                points.append([round(xv, 5), round(yv, 5)])
            else:
                points.append(None)
        except Exception:
            points.append(None)
    return {
        "label": label,
        "color": color,
        "math_json": expr_mj,
        "points": points,
    }

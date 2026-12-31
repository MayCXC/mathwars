"""Explanaria + SymPy Symbolic Algebra Engine (MathJSON-native, exact Rational 4VL probe).

Uses SymPy safely (no raw `eval`) and emits normative MathJSON (`https://cortexjs.io/math-json/`)
on every symbolic pod and plot series so Flutter's Option A widget renderer and 60fps
Explanaria grapher require zero client-side string parser.
"""

from __future__ import annotations

import itertools
import math
import re
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

import sympy as sp
from sympy.parsing.sympy_parser import (
    convert_xor,
    implicit_multiplication_application,
    parse_expr,
    standard_transformations,
)

from .mathjson import (
    MathJson,
    UndecidableTermError,
    eval_mathjson_exact,
    expr_to_mathjson,
    sympy_to_mathjson,
)

_TRANSFORMS = standard_transformations + (
    implicit_multiplication_application,
    convert_xor,
)

_ALLOWED_LOCALS: dict[str, Any] = {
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
    "pi": sp.pi,
    "e": sp.E,
    "sin": sp.sin,
    "cos": sp.cos,
    "tan": sp.tan,
    "exp": sp.exp,
    "log": sp.log,
    "ln": sp.log,
    "sqrt": sp.sqrt,
    "abs": sp.Abs,
    "Abs": sp.Abs,
    "floor": sp.floor,
    "ceiling": sp.ceiling,
    "factorial": sp.factorial,
    "isprime": sp.isprime,
}

_FORBIDDEN_RE = re.compile(r"__|import|exec|eval|open|os\.|sys\.|lambda|class|def\b", re.IGNORECASE)

_GLOBAL_DICT: dict[str, Any] = {
    "__builtins__": {},
    "Symbol": sp.Symbol,
    "Integer": sp.Integer,
    "Float": sp.Float,
    "Rational": sp.Rational,
    "Function": sp.Function,
}


def _safe_parse(expr_str: str) -> sp.Expr:
    text = (expr_str or "").strip()
    if not text or len(text) > 300:
        raise ValueError("Expression must be 1..300 characters")
    if _FORBIDDEN_RE.search(text):
        raise ValueError("Disallowed token in mathematical expression")
    text = (
        text.replace("−", "-")
        .replace("×", "*")
        .replace("·", "*")
        .replace("÷", "/")
        .replace("≤", "<=")
        .replace("≥", ">=")
        .replace("≠", "!=")
    )
    return parse_expr(text, local_dict=_ALLOWED_LOCALS, global_dict=_GLOBAL_DICT, transformations=_TRANSFORMS)


def _split_relation(raw: str) -> tuple[str | None, str, str | None]:
    norm = raw.replace("≤", "<=").replace("≥", ">=").replace("≠", "!=")
    for op in ("<=", ">=", "!=", "==", "<", ">", "="):
        if op in norm:
            lhs, rhs = norm.split(op, 1)
            return op, lhs.strip(), rhs.strip()
    return None, norm.strip(), None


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
    """Compute symbolic MathJSON pods + exact Belnap 4VL witness probe + Explanaria plot series."""
    raw = (expression or "").strip()
    if not raw:
        raise ValueError("Empty expression")

    param_map: dict[sp.Symbol, float] = {}
    for k, v in (params or {}).items():
        if k in _ALLOWED_LOCALS and isinstance(_ALLOWED_LOCALS[k], sp.Symbol):
            param_map[_ALLOWED_LOCALS[k]] = float(v)

    op, lhs_s, rhs_s = _split_relation(raw)
    pods: list[dict[str, Any]] = []
    plot_series: list[dict[str, Any]] = []
    counterexample: dict[str, Any] | None = None
    val4 = "N"
    w_pos: dict[str, str] | None = None
    w_neg: dict[str, str] | None = None
    suggested_lean_step: str = ""

    if op is not None and rhs_s is not None:
        lhs = _safe_parse(lhs_s)
        rhs = _safe_parse(rhs_s)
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

        val4, w_pos, w_neg, counterexample = _probe_relation_exact(rel_mj, op, lhs, rhs, free_syms)

        if op in ("=", "==") and diff == 0:
            val4 = "T"
            pods.append(
                {
                    "title": "Symbolic Identity",
                    "math_json": ["Equal", sympy_to_mathjson(diff_expanded), 0],
                    "latex": r"\mathrm{LHS} - \mathrm{RHS} = 0",
                    "text": "Identity holds algebraically",
                }
            )
            suggested_lean_step = f"have h_id : {lhs_s} = {rhs_s} := by omega"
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
            suggested_lean_step = f"have h_ineq : {lhs_s} {_op_lean(op)} {rhs_s} := by omega"

        if counterexample is not None:
            ce_str = ", ".join(f"{k}={v}" for k, v in counterexample["assignment"].items())
            pods.append(
                {
                    "title": f"4VL Witness ({'Refuted (F)' if val4 == 'F' else 'Overdetermined (B)'})",
                    "math_json": ["NotEqual", counterexample["lhs"], counterexample["rhs"]]
                    if op in ("=", "==")
                    else [_rel_head(op), counterexample["lhs"], counterexample["rhs"]],
                    "latex": rf"\mathrm{{Fails\ at\ }} {ce_str}\; (\mathrm{{LHS}}={counterexample['lhs']}, \mathrm{{RHS}}={counterexample['rhs']})",
                    "text": f"Fails at {ce_str} (LHS={counterexample['lhs']}, RHS={counterexample['rhs']})",
                }
            )

        x_sym = _ALLOWED_LOCALS["x"]
        plot_var = x_sym if x_sym in free_syms else (free_syms[0] if free_syms else x_sym)
        plot_series.append(_sample_curve("LHS", lhs, lhs_mj, param_map, plot_var, x_min, x_max, samples, "#38bdf8"))
        plot_series.append(_sample_curve("RHS", rhs, rhs_mj, param_map, plot_var, x_min, x_max, samples, "#f472b6"))
    else:
        expr = _safe_parse(raw)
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
            primary = _ALLOWED_LOCALS["x"] if _ALLOWED_LOCALS["x"] in free_syms else free_syms[0]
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
            plot_series.append(_sample_curve(raw, expr, expr_mj, param_map, primary, x_min, x_max, samples, "#38bdf8"))
        else:
            pods.append(
                {
                    "title": "Exact Value",
                    "math_json": sympy_to_mathjson(simp),
                    "latex": sp.latex(simp),
                    "text": str(simp),
                }
            )

    all_syms = sorted(
        list(_safe_parse(lhs_s).free_symbols | (_safe_parse(rhs_s).free_symbols if rhs_s else set())),
        key=lambda z: z.name,
    )
    primary_var_name = "x" if any(s.name == "x" for s in all_syms) else (all_syms[0].name if all_syms else "x")
    slider_vars = [s.name for s in all_syms if s.name not in (primary_var_name, "y")]

    return {
        "expression": raw,
        "math_json": expr_to_mathjson(raw),
        "val4": val4,
        "w_pos": w_pos,
        "w_neg": w_neg,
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
    op: str,
    lhs: sp.Expr,
    rhs: sp.Expr,
    free_syms: list[sp.Symbol],
) -> tuple[str, dict[str, str] | None, dict[str, str] | None, dict[str, Any] | None]:
    """Exact rational Belnap A4 sweep over integer + half-integer grid (zero IEEE-754 rounding)."""
    if not free_syms or len(free_syms) > 3:
        return "N", None, None, None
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

    if w_neg is not None and w_pos is None:
        return "F", w_pos, w_neg, ce_payload
    if w_neg is not None and w_pos is not None:
        return "B", w_pos, w_neg, ce_payload
    return "N", w_pos, w_neg, None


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

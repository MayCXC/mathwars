"""Applied Algebra & Exploration REPL engine (WolframAlpha pods + Desmos reactive sampling).

Uses SymPy safely (no raw `eval`) to provide:
- Multi-pod symbolic computation (exact LaTeX, simplify, factor, expand, solve, diff)
- Counterexample search over integers/rationals for algebraic identities and inequalities
- 2D curve & inequality sampling with parameter substitution for reactive Flutter plotting
"""

from __future__ import annotations

import math
import re
from collections.abc import Mapping
from typing import Any

import sympy as sp
from sympy.parsing.sympy_parser import (
    convert_xor,
    implicit_multiplication_application,
    parse_expr,
    standard_transformations,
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
    # Convert unicode math operators cleanly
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
    for op in ("<=", ">=", "!=", "==", "<", ">", "="):
        if op in raw:
            lhs, rhs = raw.split(op, 1)
            return op, lhs.strip(), rhs.strip()
    return None, raw.strip(), None


def evaluate_algebra_repl(
    expression: str,
    *,
    params: Mapping[str, float] | None = None,
    x_min: float = -8.0,
    x_max: float = 8.0,
    samples: int = 240,
) -> dict[str, Any]:
    """Compute WolframAlpha-style symbolic pods + counterexample probe + Desmos-style plot samples."""
    raw = (expression or "").strip()
    if not raw:
        raise ValueError("Empty expression")

    param_map: dict[sp.Symbol, float] = {}
    for k, v in (params or {}).items():
        if k in _ALLOWED_LOCALS and isinstance(_ALLOWED_LOCALS[k], sp.Symbol):
            param_map[_ALLOWED_LOCALS[k]] = float(v)

    op, lhs_s, rhs_s = _split_relation(raw)
    pods: list[dict[str, str]] = []
    plot_series: list[dict[str, Any]] = []
    counterexample: dict[str, Any] | None = None
    suggested_lean_step: str = ""

    if op is not None and rhs_s is not None:
        lhs = _safe_parse(lhs_s)
        rhs = _safe_parse(rhs_s)
        diff = sp.simplify(lhs - rhs)
        diff_expanded = sp.expand(lhs - rhs)
        diff_factored = sp.factor(diff_expanded)
        free_syms = sorted(list((lhs - rhs).free_symbols), key=lambda s: s.name)

        pods.append({"title": "Input", "latex": f"{sp.latex(lhs)} {_op_latex(op)} {sp.latex(rhs)}", "text": raw})
        pods.append({"title": "Difference (LHS - RHS)", "latex": sp.latex(diff_expanded), "text": str(diff_expanded)})
        if diff_factored != diff_expanded:
            pods.append({"title": "Factored Difference", "latex": sp.latex(diff_factored), "text": str(diff_factored)})

        if op in ("=", "=="):
            if diff == 0:
                pods.append({"title": "Identity Check", "latex": r"\text{Algebraically identical (LHS - RHS} = 0\text{)}", "text": "Identity holds symbolically"})
                suggested_lean_step = f"have h_id : {lhs_s} = {rhs_s} := by omega"
            else:
                sols = _safe_solve(diff, free_syms)
                if sols is not None:
                    pods.append({"title": "Solutions", "latex": sp.latex(sols), "text": str(sols)})
                counterexample = _find_counterexample(op, lhs, rhs, free_syms)
        else:
            counterexample = _find_counterexample(op, lhs, rhs, free_syms)
            if counterexample is None:
                pods.append({"title": "Probe Status", "latex": r"\text{No counterexample in } [-8, 8]^k", "text": "No counterexample found in grid [-8, 8]"})
                suggested_lean_step = f"have h_ineq : {lhs_s} {_op_lean(op)} {rhs_s} := by omega"

        if counterexample is not None:
            ce_str = ", ".join(f"{k}={v}" for k, v in counterexample["assignment"].items())
            pods.append({
                "title": "Counterexample Found",
                "latex": rf"\text{{Fails at }} {ce_str}\; (\text{{LHS}}={counterexample['lhs']}, \text{{RHS}}={counterexample['rhs']})",
                "text": f"Fails at {ce_str} (LHS={counterexample['lhs']}, RHS={counterexample['rhs']})",
            })

        # Plot LHS and RHS over x (substituting slider params)
        x_sym = _ALLOWED_LOCALS["x"]
        if x_sym in free_syms or len(free_syms) <= 1:
            plot_var = x_sym if x_sym in free_syms else (free_syms[0] if free_syms else x_sym)
            plot_series.append(_sample_curve("LHS", lhs.subs(param_map), plot_var, x_min, x_max, samples, "#38bdf8"))
            plot_series.append(_sample_curve("RHS", rhs.subs(param_map), plot_var, x_min, x_max, samples, "#f472b6"))
    else:
        expr = _safe_parse(raw)
        simp = sp.simplify(expr)
        expd = sp.expand(expr)
        fact = sp.factor(expd)
        free_syms = sorted(list(expr.free_symbols), key=lambda s: s.name)

        pods.append({"title": "Input", "latex": sp.latex(expr), "text": str(expr)})
        if simp != expr:
            pods.append({"title": "Simplified", "latex": sp.latex(simp), "text": str(simp)})
        if expd != expr and expd != simp:
            pods.append({"title": "Expanded", "latex": sp.latex(expd), "text": str(expd)})
        if fact != expr and fact != expd:
            pods.append({"title": "Factored", "latex": sp.latex(fact), "text": str(fact)})
            suggested_lean_step = f"{expr} = {fact}"
        elif expd != expr:
            suggested_lean_step = f"{expr} = {expd}"

        if free_syms:
            primary = _ALLOWED_LOCALS["x"] if _ALLOWED_LOCALS["x"] in free_syms else free_syms[0]
            deriv = sp.diff(expr, primary)
            if deriv != 0:
                pods.append({"title": f"d/d{primary.name}", "latex": sp.latex(deriv), "text": str(deriv)})
            sols = _safe_solve(expr, [primary])
            if sols is not None:
                pods.append({"title": f"Roots ({primary.name})", "latex": sp.latex(sols), "text": str(sols)})
            plot_series.append(_sample_curve(raw, expr.subs(param_map), primary, x_min, x_max, samples, "#38bdf8"))
        else:
            val = float(expr.evalf()) if expr.is_real else str(expr.evalf())
            pods.append({"title": "Numeric Value", "latex": str(val), "text": str(val)})

    slider_vars = [
        s.name for s in sorted(list(_safe_parse(lhs_s).free_symbols | (_safe_parse(rhs_s).free_symbols if rhs_s else set())), key=lambda z: z.name)
        if s.name not in ("x", "y")
    ]
    return {
        "expression": raw,
        "pods": pods,
        "counterexample": counterexample,
        "suggested_lean_step": suggested_lean_step,
        "slider_vars": slider_vars[:4],
        "plot": {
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


def _find_counterexample(
    op: str,
    lhs: sp.Expr,
    rhs: sp.Expr,
    free_syms: list[sp.Symbol],
) -> dict[str, Any] | None:
    """Fast bounded integer/half-integer counterexample search (up to 3 variables)."""
    if not free_syms or len(free_syms) > 3:
        return None
    grid = (0, 1, -1, 2, -2, 3, -3, 4, 5, 8, -5)
    try:
        fn_l = sp.lambdify(free_syms, lhs, modules=["math"])
        fn_r = sp.lambdify(free_syms, rhs, modules=["math"])
    except Exception:
        return None

    import itertools

    for vals in itertools.product(grid, repeat=len(free_syms)):
        try:
            lv = float(fn_l(*vals))
            rv = float(fn_r(*vals))
            if not (math.isfinite(lv) and math.isfinite(rv)):
                continue
        except Exception:
            continue
        holds = (
            abs(lv - rv) <= 1e-9 if op in ("=", "==")
            else (lv <= rv + 1e-9 if op == "<="
            else (lv >= rv - 1e-9 if op == ">="
            else (lv < rv - 1e-9 if op == "<"
            else (lv > rv + 1e-9 if op == ">"
            else abs(lv - rv) > 1e-9))))
        )
        if not holds:
            return {
                "assignment": {s.name: v for s, v in zip(free_syms, vals)},
                "lhs": round(lv, 6),
                "rhs": round(rv, 6),
            }
    return None


def _sample_curve(
    label: str,
    expr: sp.Expr,
    var: sp.Symbol,
    x_min: float,
    x_max: float,
    samples: int,
    color: str,
) -> dict[str, Any]:
    points: list[list[float] | None] = []
    n = max(32, min(600, int(samples)))
    if len(expr.free_symbols - {var}) > 0:
        # Substitute 1.0 for any unassigned extra parameter so the curve still renders immediately
        expr = expr.subs({s: 1.0 for s in (expr.free_symbols - {var})})
    try:
        fn = sp.lambdify(var, expr, modules=["math"])
    except Exception:
        return {"label": label, "color": color, "points": []}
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
    return {"label": label, "color": color, "points": points}

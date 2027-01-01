"""Flat Fitch derivation reducer with Hazel 3-state hole verification, exact rational witnesses, and rule extraction.

Composes:
- Rui Ueyama (`chibicc` / `mold`): uniform flat depth-tagged `Cell` array with decoupled scope & domain passes.
- Frederic Fitch (*Symbolic Logic*, 1952): flagged variables, subordinate vertical scope bars, and scope visibility
  (`min_{k in [i..j]} depth[k] >= depth[i]`).
- Hazel Deriver (`Zhong & Omar 2025`, arXiv:2506.10781 §III-B) & Hazel error holes (POPL '24):
  3-state syntactic node verification (`verified` | `indeterminate` | `erroneous`) orthogonal to
  model-theoretic domain satisfaction (`witness` in S_Gamma cap S_phi, `counterexample` in S_Gamma \\ S_phi).
- Desmos expression-list row projection (`plotted` visibility toggle + per-row `plot_color`).
"""

from __future__ import annotations

import itertools
import json
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Literal

from .fitch import (
    CompiledFitch,
    FitchLine,
    FitchScope,
    fitch_to_lean,
    lean_to_fitch,
)
from .lean_lexer import is_lean_ident, parse_num_literal
from .mathjson import (
    MathJson,
    UndecidableTermError,
    collect_free_symbols,
    eval_mathjson_exact,
    expr_to_mathjson,
    mathjson_to_latex,
    mathjson_to_lean,
    negate_mathjson,
    parse_lean_signature,
    unwrap_mathjson,
)

CellRole = Literal["domain", "hypothesis", "let", "claim", "calc", "goal"]
HoleKind = Literal["empty_hole", "filled", "error_hole"]
LatticeStatus = Literal["indeterminate", "proved", "refuted", "contradiction"]

LATTICE_LABELS: dict[str, str] = {
    "indeterminate": "Indeterminate",
    "proved": "Proved",
    "refuted": "Refuted",
    "contradiction": "Contradiction (⊥)",
}


def lattice_from_bits(proved_bit: bool, refuted_bit: bool) -> LatticeStatus:
    """Product join-semilattice `(p, r) in 2 x 2` from decoupled proof (`p`) and refutation (`r`) passes."""
    if proved_bit and refuted_bit:
        return "contradiction"
    if proved_bit:
        return "proved"
    if refuted_bit:
        return "refuted"
    return "indeterminate"


def lattice_to_bits(status: LatticeStatus) -> tuple[bool, bool]:
    return (
        status in ("proved", "contradiction"),
        status in ("refuted", "contradiction"),
    )


def lattice_join(a: LatticeStatus, b: LatticeStatus) -> LatticeStatus:
    """Monotone CvRDT join `(p1, r1) ⊔ (p2, r2) = (p1 ∨ p2, r1 ∨ r2)`."""
    pa, ra = lattice_to_bits(a)
    pb, rb = lattice_to_bits(b)
    return lattice_from_bits(pa or pb, ra or rb)


ROW_PLOT_PALETTE: tuple[str, ...] = (
    "#2563eb",
    "#c2410c",
    "#15803d",
    "#7e22ce",
    "#b45309",
    "#0f766e",
)

THEORY_RULES: tuple[dict[str, Any], ...] = (
    {
        "id": "rule_sub_sq",
        "label": "(u − v)² = u² − 2uv + v²",
        "wildcards": ["u", "v"],
        "from_math_json": expr_to_mathjson("(u - v) * (u - v)"),
        "to_math_json": expr_to_mathjson("u * u - 2 * u * v + v * v"),
        "formula": "∀ u v : Int, (u - v) * (u - v) = u * u - 2 * u * v + v * v",
        "lean_lemma": "MathWars.int_sub_sq",
    },
    {
        "id": "rule_add_sq",
        "label": "(u + v)² = u² + 2uv + v²",
        "wildcards": ["u", "v"],
        "from_math_json": expr_to_mathjson("(u + v) * (u + v)"),
        "to_math_json": expr_to_mathjson("u * u + 2 * u * v + v * v"),
        "formula": "∀ u v : Int, (u + v) * (u + v) = u * u + 2 * u * v + v * v",
        "lean_lemma": "MathWars.int_add_sq",
    },
    {
        "id": "rule_diff_sq",
        "label": "u² − v² = (u − v)(u + v)",
        "wildcards": ["u", "v"],
        "from_math_json": expr_to_mathjson("u * u - v * v"),
        "to_math_json": expr_to_mathjson("(u - v) * (u + v)"),
        "formula": "∀ u v : Int, u * u - v * v = (u - v) * (u + v)",
        "lean_lemma": "MathWars.int_sq_sub_sq",
    },
    {
        "id": "rule_sq_nonneg",
        "label": "0 ≤ u²",
        "wildcards": ["u"],
        "from_math_json": "Nothing",
        "to_math_json": expr_to_mathjson("0 <= u * u"),
        "formula": "0 ≤ (a - b) * (a - b)",
        "lean_lemma": "MathWars.int_sq_nonneg",
    },
    {
        "id": "rule_am_gm",
        "label": "2uv ≤ u² + v²",
        "wildcards": ["u", "v"],
        "from_math_json": "Nothing",
        "to_math_json": expr_to_mathjson("2 * u * v <= u * u + v * v"),
        "formula": "2 * a * b ≤ a * a + b * b",
        "lean_lemma": "MathWars.int_am_gm",
    },
)


def _fmt_frac(val: Fraction | bool) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if val.denominator == 1:
        return str(int(val))
    return f"{val.numerator}/{val.denominator}"


def _is_open_hole_fields(role: str, rule: str, tactic: str) -> bool:
    if role not in ("claim", "calc", "goal"):
        return False
    r = (rule or "").strip().lower()
    t = (tactic or "").strip().lower()
    return r in ("?", "hole", "open", "sorry", "") or t in ("?", "sorry")


@dataclass
class DomainSpec:
    """Fitch 1952 flagged variable `[x : Sort in lo..hi]`."""

    var: str
    sort: str = "Integers"  # "NaturalNumbers" | "Integers" | "Rationals" | "RealNumbers" | "Booleans"
    lo: int = -4
    hi: int = 4
    num_items: int = 9

    def sample_fractions(self) -> list[Fraction]:
        if self.sort == "Booleans":
            return []
        lo_i = max(0, self.lo) if self.sort == "NaturalNumbers" else self.lo
        hi_i = max(lo_i, self.hi)
        if self.sort in ("NaturalNumbers", "Integers"):
            pts = [Fraction(v) for v in range(lo_i, hi_i + 1)]
            if self.sort == "NaturalNumbers" and Fraction(40) not in pts and len(pts) <= 20:
                pts.append(Fraction(40))
            return pts[:25]
        steps = max(2, min(25, self.num_items))
        span = Fraction(hi_i - lo_i)
        return [Fraction(lo_i) + (span * i) / (steps - 1) for i in range(steps)]

    def to_dict(self) -> dict[str, Any]:
        return {
            "var": self.var,
            "sort": self.sort,
            "lo": self.lo,
            "hi": self.hi,
            "num_items": self.num_items,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> DomainSpec:
        return cls(
            var=str(data.get("var") or "x"),
            sort=str(data.get("sort") or "Integers"),
            lo=int(data.get("lo", -4)),
            hi=int(data.get("hi", 4)),
            num_items=int(data.get("num_items", 9)),
        )


@dataclass
class Cell:
    """Uniform flat row record in a Fitch derivation."""

    id: str
    depth: int = 0
    role: CellRole = "claim"
    label: str = ""
    formula: str = ""
    rule: str = "Have"
    refs: list[str] = field(default_factory=list)
    tactic: str = ""
    plotted: bool = False
    plot_color: str = ""
    domain: DomainSpec | None = None
    math_json: MathJson = "Nothing"
    latex: str = ""
    hole_kind: HoleKind = "empty_hole"
    proved_bit: bool = False
    refuted_bit: bool = False
    witness: dict[str, str] | None = None
    counterexample: dict[str, str] | None = None
    vacuous_hypotheses: bool = False
    scope_error: str = ""
    diagnostic: str = ""
    reflection_note: str = ""

    @property
    def lattice(self) -> LatticeStatus:
        return lattice_from_bits(self.proved_bit, self.refuted_bit)

    def refresh_projections(self) -> None:
        if self.role == "domain" and self.domain is not None:
            d = self.domain
            if d.sort == "Booleans":
                self.formula = f"[{d.var} : Prop]"
                self.math_json = ["HasType", d.var, "Booleans"]
                self.latex = mathjson_to_latex(self.math_json)
                return
            sort_sym = {
                "NaturalNumbers": "Nat",
                "Integers": "Int",
                "Rationals": "Rat",
                "RealNumbers": "Real",
            }.get(d.sort, "Int")
            self.formula = f"[{d.var} : {sort_sym} ∈ {d.lo}..{d.hi}]"
            self.math_json = ["Element", d.var, d.sort]
            self.latex = mathjson_to_latex(self.math_json)
            return
        raw = self.formula.strip()
        if raw.startswith("_ "):
            raw_clean = raw[2:].strip()
            if raw_clean.startswith(("=", "≤", "<", "≥", ">")):
                op_ch = raw_clean[0]
                rhs_s = raw_clean[1:].strip()
                head = {"=": "Equal", "≤": "LessEqual", "<": "Less", "≥": "GreaterEqual", ">": "Greater"}[op_ch]
                self.math_json = [head, "_", expr_to_mathjson(rhs_s)]
            else:
                self.math_json = expr_to_mathjson(raw_clean)
        else:
            self.math_json = expr_to_mathjson(raw) if raw else "Nothing"
        self.latex = mathjson_to_latex(self.math_json) if self.math_json != "Nothing" else ""

    def to_dict(self) -> dict[str, Any]:
        self.refresh_projections()
        lat = self.lattice
        return {
            "id": self.id,
            "depth": self.depth,
            "role": self.role,
            "label": self.label,
            "formula": self.formula,
            "math_json": self.math_json,
            "latex": self.latex,
            "rule": self.rule,
            "refs": list(self.refs),
            "tactic": self.tactic,
            "plotted": self.plotted,
            "plot_color": self.plot_color,
            "domain": self.domain.to_dict() if self.domain else None,
            "hole_kind": self.hole_kind,
            "lattice": lat,
            "lattice_label": LATTICE_LABELS[lat],
            "proved_bit": self.proved_bit,
            "refuted_bit": self.refuted_bit,
            "witness": self.witness,
            "counterexample": self.counterexample,
            "vacuous_hypotheses": self.vacuous_hypotheses,
            "scope_error": self.scope_error,
            "diagnostic": self.diagnostic,
            "reflection_note": self.reflection_note,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Cell:
        dom = DomainSpec.from_dict(data["domain"]) if isinstance(data.get("domain"), dict) else None
        role = data.get("role") or "claim"
        rule = str(data.get("rule") or "Have")
        tactic = str(data.get("tactic") or "")
        witness_raw = data.get("witness") if isinstance(data.get("witness"), dict) else data.get("w_pos")
        ce_raw = data.get("counterexample") if isinstance(data.get("counterexample"), dict) else data.get("w_neg")

        if "proved_bit" in data or "refuted_bit" in data:
            p_bit = bool(data.get("proved_bit", False))
            r_bit = bool(data.get("refuted_bit", False))
        elif data.get("lattice") in ("indeterminate", "proved", "refuted", "contradiction"):
            p_bit, r_bit = lattice_to_bits(data["lattice"])
        else:
            legacy = str(data.get("verification") or data.get("status") or data.get("val4") or "")
            p_bit = legacy in ("verified", "proved", "T")
            r_bit = isinstance(ce_raw, dict) or legacy in ("refuted", "F")

        raw_hk = data.get("hole_kind")
        if raw_hk not in ("empty_hole", "filled", "error_hole"):
            raw_hk = "empty_hole" if _is_open_hole_fields(role, rule, tactic) else "filled"

        c = cls(
            id=str(data.get("id") or "c0"),
            depth=max(0, int(data.get("depth", 0))),
            role=role,
            label=str(data.get("label") or ""),
            formula=str(data.get("formula") or ""),
            rule=rule,
            refs=[str(r) for r in (data.get("refs") or ())],
            tactic=tactic,
            plotted=bool(data.get("plotted", False)),
            plot_color=str(data.get("plot_color") or ""),
            domain=dom,
            hole_kind=raw_hk,
            proved_bit=p_bit,
            refuted_bit=r_bit,
            witness=dict(witness_raw) if isinstance(witness_raw, dict) else None,
            counterexample=dict(ce_raw) if isinstance(ce_raw, dict) else None,
            vacuous_hypotheses=bool(data.get("vacuous_hypotheses", False)),
            scope_error=str(data.get("scope_error") or ""),
            diagnostic=str(data.get("diagnostic") or ""),
            reflection_note=str(data.get("reflection_note") or ""),
        )
        c.refresh_projections()
        return c


@dataclass
class Sheet:
    """Flat Fitch derivation state."""

    theorem_name: str = ""
    theorem_signature: str = ""
    goal_formula: str = ""
    goal_math_json: MathJson = "Nothing"
    cells: list[Cell] = field(default_factory=list)
    last_op: list[Any] = field(default_factory=lambda: ["@init"])
    reflection_log: str = ""

    def to_dict(self) -> dict[str, Any]:
        assign_row_plot_colors(self)
        g_mj = expr_to_mathjson(self.goal_formula) if self.goal_formula else self.goal_math_json
        sig_mj = expr_to_mathjson(self.theorem_signature) if self.theorem_signature else g_mj
        return {
            "theorem_name": self.theorem_name,
            "theorem_signature": self.theorem_signature,
            "signature_math_json": sig_mj,
            "goal_formula": self.goal_formula,
            "goal_math_json": g_mj,
            "kind": "hypothetical"
            if any(c.role == "hypothesis" and c.depth == 0 for c in self.cells)
            else "categorical",
            "cells": [c.to_dict() for c in self.cells],
            "fitch_text": format_homoiconic_fitch(self),
            "plot_specs": extract_plot_specs(self),
            "rules": extract_active_rules(self),
            "lattice_summary": summarize_lattice(self),
            "hole_summary": summarize_holes(self),
            "counterexample_count": sum(
                1 for c in self.cells if c.role in ("claim", "calc", "goal") and c.counterexample is not None
            ),
            "last_op": self.last_op,
            "reflection_log": self.reflection_log,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Sheet:
        cells = [Cell.from_dict(c) for c in (data.get("cells") or ())]
        goal_f = str(data.get("goal_formula") or "")
        s = cls(
            theorem_name=str(data.get("theorem_name") or ""),
            theorem_signature=str(data.get("theorem_signature") or ""),
            goal_formula=goal_f,
            goal_math_json=expr_to_mathjson(goal_f) if goal_f else "Nothing",
            cells=cells,
            last_op=list(data.get("last_op") or ["@init"]),
            reflection_log=str(data.get("reflection_log") or ""),
        )
        run_all_sheet_passes(s)
        return s


# --- Pass 1: Conversions (Lean 4 <-> FitchScope <-> Flat Sheet <-> Homoiconic Fitch Text) ---


def _extract_domains_and_hypotheses(signature: str) -> tuple[list[Cell], str]:
    """Decompose Lean theorem binders into Fitch 1952 Flagged `domain` cells vs `hypothesis` cells."""
    parsed = parse_lean_signature(signature)
    cells: list[Cell] = []
    d_idx = 0
    h_idx = 0
    sort_map = {
        "Nat": ("NaturalNumbers", 0, 8, 9),
        "ℕ": ("NaturalNumbers", 0, 8, 9),
        "Int": ("Integers", -4, 4, 9),
        "ℤ": ("Integers", -4, 4, 9),
        "Rat": ("Rationals", -4, 4, 9),
        "ℚ": ("Rationals", -4, 4, 9),
        "Real": ("RealNumbers", -4, 4, 17),
        "ℝ": ("RealNumbers", -4, 4, 17),
        "Prop": ("Booleans", 0, 1, 2),
    }
    for binder in parsed.binders:
        typ = binder.type_str.strip()
        if typ in sort_map:
            sort_name, lo, hi, n_items = sort_map[typ]
            for nm in binder.names:
                d_idx += 1
                c = Cell(
                    id=f"d{d_idx}",
                    depth=0,
                    role="domain",
                    label=nm,
                    rule="Flagged",
                    domain=DomainSpec(var=nm, sort=sort_name, lo=lo, hi=hi, num_items=n_items),
                    hole_kind="filled",
                    proved_bit=True,
                )
                c.refresh_projections()
                cells.append(c)
        else:
            for nm in binder.names:
                h_idx += 1
                c = Cell(
                    id=f"h{h_idx}",
                    depth=0,
                    role="hypothesis",
                    label=nm,
                    formula=typ,
                    rule="Hypothesis",
                    plotted=True,
                    hole_kind="filled",
                    proved_bit=True,
                )
                c.refresh_projections()
                cells.append(c)
    return cells, parsed.goal_str


def assign_row_plot_colors(sheet: Sheet) -> None:
    """Assign stable Desmos-style series colors to visible Fitch rows."""
    vis_idx = 0
    for c in sheet.cells:
        if c.role == "domain":
            c.plot_color = ""
            continue
        c.plot_color = ROW_PLOT_PALETTE[vis_idx % len(ROW_PLOT_PALETTE)]
        vis_idx += 1


def fitch_scope_to_sheet(
    root: FitchScope,
    *,
    theorem_name: str = "",
    theorem_signature: str = "",
) -> Sheet:
    """Flatten a nested `FitchScope` into a uniform Ueyama `Sheet` cell array."""
    header_cells, goal_str = _extract_domains_and_hypotheses(theorem_signature)
    out: list[Cell] = list(header_cells)

    def walk(scope: FitchScope, depth: int) -> None:
        for a in scope.assumptions:
            if a.kind == "premise":
                continue
            formula = a.formula
            if formula.startswith(f"{a.label} :"):
                formula = formula.split(":", 1)[1].strip()
            elif formula.startswith("assume "):
                formula = formula[7:].strip()
            c = Cell(
                id=a.id,
                depth=depth,
                role="hypothesis",
                label=a.label,
                formula=formula,
                rule="Hypothesis",
                tactic=a.tactic,
                plotted=True,
                hole_kind="filled",
                proved_bit=True,
            )
            c.refresh_projections()
            out.append(c)

        for item in scope.items:
            if isinstance(item, FitchScope):
                walk(item, depth + 1)
            else:
                if item.kind == "premise":
                    continue
                role: CellRole = "calc" if item.kind == "calc" else ("goal" if item.kind == "goal" else "claim")
                rule = "Reit" if item.rule.lower() in ("reit", "reiterate") else item.rule
                c = Cell(
                    id=item.id,
                    depth=depth,
                    role=role,
                    label=item.label,
                    formula=item.formula,
                    rule=rule,
                    refs=list(item.refs),
                    tactic=item.tactic,
                    plotted=(role == "goal"),
                    hole_kind="empty_hole" if _is_open_hole_fields(role, rule, item.tactic) else "filled",
                )
                c.refresh_projections()
                out.append(c)

    walk(root, 0)
    if goal_str and not any(c.role in ("claim", "calc", "goal") for c in out):
        goal_cell = Cell(
            id="goal",
            depth=0,
            role="goal",
            formula=goal_str,
            rule="?",
            tactic="sorry",
            plotted=True,
            hole_kind="empty_hole",
        )
        goal_cell.refresh_projections()
        out.append(goal_cell)

    if not any(c.plotted for c in out if c.role != "domain"):
        for c in out:
            if c.role in ("goal", "claim", "let", "hypothesis") and c.math_json != "Nothing":
                c.plotted = True
                break

    sheet = Sheet(
        theorem_name=theorem_name,
        theorem_signature=theorem_signature,
        goal_formula=goal_str,
        goal_math_json=expr_to_mathjson(goal_str) if goal_str else "Nothing",
        cells=out,
    )
    run_all_sheet_passes(sheet)
    return sheet


def lean_to_sheet(
    tactic_body: str,
    *,
    theorem_name: str = "",
    theorem_signature: str = "",
) -> Sheet:
    """Parse a Lean 4 tactic script directly into a witness-evaluated `Sheet`."""
    fitch_root = lean_to_fitch(tactic_body, theorem_signature=theorem_signature)
    return fitch_scope_to_sheet(
        fitch_root,
        theorem_name=theorem_name,
        theorem_signature=theorem_signature,
    )


def _lean_formula_for_cell(c: Cell) -> str:
    """Project a cell's formula into valid Lean 4 syntax through `MathJSON` when parseable."""
    raw = (c.formula or "").strip()
    if not raw or c.role == "calc" or raw.startswith("_ "):
        return raw
    # Preserve raw Lean expressions that already use Lean-only syntax (`∣`, `∃`, binder `(x : T)`, `MathWars.`)
    if any(tok in raw for tok in ("∣", "⟨", "⟩", " : ")):
        return raw
    c.refresh_projections()
    if c.math_json != "Nothing":
        return mathjson_to_lean(c.math_json)
    return raw


def _is_fitch_bar_open(cells: list[Cell], i: int, j: int) -> bool:
    """True iff row `i <= j` belongs to an active enclosing Fitch bar at row `j`.

    Enforces both depth non-drop (`min_{k in [i..j]} depth[k] >= depth[i]`) and sibling-bar
    separation (a `hypothesis` row at `1 <= d <= depth[i]` after a body row at `depth >= d`
    opens a fresh sibling bar, closing the preceding bar at `d`).
    """
    if i > j:
        return False
    d_i = cells[i].depth
    for k in range(i, j + 1):
        if cells[k].depth < d_i:
            return False
    if d_i == 0:
        return True
    for m in range(i + 1, j + 1):
        d_m = cells[m].depth
        if 1 <= d_m <= d_i and cells[m].role == "hypothesis":
            if any(cells[b].depth >= d_m and cells[b].role not in ("domain", "hypothesis") for b in range(i, m)):
                return False
    return True


def sheet_to_fitch_scope(sheet: Sheet) -> FitchScope:
    """Project a flat `Sheet` back into a nested `FitchScope` tree for Lean 4 compilation."""
    premises: list[FitchLine] = []
    for c in sheet.cells:
        if c.depth == 0 and c.role == "hypothesis":
            premises.append(
                FitchLine(
                    id=c.id,
                    label=c.label,
                    formula=f"{c.label} : {c.formula}" if c.label else c.formula,
                    rule="Hypothesis",
                    kind="premise",
                )
            )
    root = FitchScope(
        id="s_root",
        kind="root",
        title=f"Goal: {sheet.goal_formula}" if sheet.goal_formula else "Derivation",
        assumptions=premises,
        items=[],
    )
    stack: list[FitchScope] = [root]

    for c in sheet.cells:
        if c.role == "domain" or (c.depth == 0 and c.role == "hypothesis"):
            continue
        target_depth = max(0, c.depth)
        while len(stack) - 1 > target_depth:
            stack.pop()
        # Sibling subordinate bar at the same depth (e.g. Case 2 of `∨E`, or `IndStep` after `IndBase`):
        if c.role == "hypothesis" and target_depth >= 1 and len(stack) - 1 == target_depth and len(stack[-1].items) > 0:
            stack.pop()
        while len(stack) - 1 < target_depth:
            r_low = (c.rule or "").strip().lower()
            if r_low == "bycontra":
                skind = "by_contra"
                split_e = ""
            elif r_low == "indbase":
                skind = "induction_zero"
                split_e = c.refs[0] if c.refs else "n"
            elif r_low == "indstep":
                skind = "induction_succ"
                split_e = c.refs[0] if c.refs else "k"
            elif r_low == "caseleft":
                skind = "case"
                split_e = f"rcases:{c.refs[0]}" if c.refs else "rcases:h"
            elif r_low == "caseright":
                skind = "case"
                split_e = ""
            else:
                skind = "subproof"
                split_e = ""
            sub = FitchScope(
                id=f"s_{c.id}",
                kind=skind,
                title="Subordinate Proof",
                split_expr=split_e,
                assumptions=[],
                items=[],
            )
            stack[-1].items.append(sub)
            stack.append(sub)

        cur = stack[-1]
        if c.role == "hypothesis" and len(cur.items) == 0:
            if cur.kind == "induction_zero":
                continue
            if cur.kind == "induction_succ":
                k_var = c.refs[0] if c.refs else "k"
                cur.assumptions.append(
                    FitchLine(id=f"{c.id}_k", label=k_var, formula=k_var, rule="Assume", kind="assumption")
                )
            cur.assumptions.append(
                FitchLine(
                    id=c.id,
                    label=c.label,
                    formula=_lean_formula_for_cell(c),
                    rule="Hypothesis",
                    kind="assumption",
                    tactic=c.tactic,
                )
            )
            if c.label:
                cur.title = f"Subordinate Proof ({c.label})"
            continue

        if c.role == "let":
            lhs_lbl = c.label or f"let_{c.id}"
            lean_rhs = _lean_formula_for_cell(c)
            cur.items.append(
                FitchLine(
                    id=c.id,
                    label=lhs_lbl,
                    formula=f"{lhs_lbl} = {lean_rhs}" if "=" not in lean_rhs else lean_rhs,
                    rule="Have",
                    tactic=c.tactic or "rfl",
                    kind="step",
                )
            )
            continue

        kind = "calc" if c.role == "calc" else ("goal" if c.role == "goal" else "step")
        cur.items.append(
            FitchLine(
                id=c.id,
                label=c.label,
                formula=_lean_formula_for_cell(c),
                rule=c.rule,
                refs=list(c.refs),
                tactic=c.tactic,
                kind=kind,
            )
        )
    return root


def sheet_to_lean(sheet: Sheet) -> CompiledFitch:
    """Compile a flat `Sheet` into an indented Lean 4 tactic body + line-to-cell source map."""
    scope = sheet_to_fitch_scope(sheet)
    return fitch_to_lean(scope)


def format_homoiconic_fitch(sheet: Sheet) -> str:
    """Render canonical homoiconic Fitch 1952 text (`1 | | h1 : φ  [Rule refs]`)."""
    lines: list[str] = []
    for idx, c in enumerate(sheet.cells, start=1):
        bars = "| " * (c.depth + 1)
        if c.role == "domain" and c.domain is not None:
            body = c.formula
        elif c.label:
            sep = ":=" if c.role == "let" else ":"
            body = f"{c.label} {sep} {c.formula}"
        else:
            body = c.formula
        cite = c.rule
        if c.refs:
            cite = f"{c.rule} {', '.join(c.refs)}"
        elif c.tactic and c.tactic.lower() != c.rule.lower():
            cite = f"{c.rule}: {c.tactic}"
        lines.append(f"{idx:>2} {bars}{body:<42} [{cite}]")
    return "\n".join(lines)


def _scan_fitch_row_line(raw_ln: str) -> tuple[int, str, str] | None:
    """Scan `1 | | body [cite]` via character-level bar & balanced-bracket parsing (zero regexes)."""
    n = len(raw_ln)
    i = 0
    while i < n and raw_ln[i].isspace():
        i += 1
    num_start = i
    while i < n and raw_ln[i].isdigit():
        i += 1
    if i > num_start and i < n and raw_ln[i].isspace():
        while i < n and raw_ln[i].isspace():
            i += 1
    else:
        i = num_start

    bars = 0
    while i < n and raw_ln[i] == "|":
        bars += 1
        i += 1
        while i < n and raw_ln[i].isspace():
            i += 1
    if bars == 0:
        return None

    rest = raw_ln[i:].strip()
    if not rest:
        return None

    body_raw = rest
    cite_raw = "Have"
    if rest.endswith("]"):
        bdepth = 0
        open_pos = -1
        for j in range(len(rest) - 1, -1, -1):
            if rest[j] == "]":
                bdepth += 1
            elif rest[j] == "[":
                bdepth -= 1
                if bdepth == 0:
                    open_pos = j
                    break
        if open_pos > 0:
            body_raw = rest[:open_pos].strip()
            cite_raw = rest[open_pos + 1 : -1].strip() or "Have"

    return max(0, bars - 1), body_raw, cite_raw


def _try_parse_domain_bracket(body_raw: str) -> tuple[str, str, int, int] | None:
    """Parse `[x : Int ∈ -4..4]` or `[x : Int in -4..4]` without regular expressions."""
    if not (body_raw.startswith("[") and body_raw.endswith("]")):
        return None
    inner = body_raw[1:-1].strip()
    if ":" not in inner or ".." not in inner:
        return None
    vname, rhs = inner.split(":", 1)
    vname = vname.strip()
    if not is_lean_ident(vname):
        return None
    rhs = rhs.strip()
    if "∈" in rhs:
        s_raw, rng = rhs.split("∈", 1)
    elif " in " in rhs:
        s_raw, rng = rhs.split(" in ", 1)
    else:
        return None
    s_raw = s_raw.strip()
    lo_s, hi_s = rng.strip().split("..", 1)
    lo_v = parse_num_literal(lo_s)
    hi_v = parse_num_literal(hi_s)
    if not isinstance(lo_v, int) or not isinstance(hi_v, int):
        return None
    return vname, s_raw, lo_v, hi_v


def _split_top_level_label(body_raw: str) -> tuple[str, str, str]:
    """Split `label := expr` or `label : expr` at delimiter depth 0 when `label` is a valid identifier."""
    depth = 0
    n = len(body_raw)
    for i, ch in enumerate(body_raw):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0:
            if body_raw.startswith(":=", i):
                lhs = body_raw[:i].strip()
                if is_lean_ident(lhs):
                    return "let", lhs, body_raw[i + 2 :].strip()
                break
            if ch == ":" and not (i + 1 < n and body_raw[i + 1] == "="):
                lhs = body_raw[:i].strip()
                if is_lean_ident(lhs):
                    return "claim", lhs, body_raw[i + 1 :].strip()
                break
    return "claim", "", body_raw


def parse_homoiconic_fitch(
    fitch_text: str,
    *,
    theorem_name: str = "",
    theorem_signature: str = "",
) -> Sheet:
    """Parse canonical homoiconic Fitch text (`1 | | h : φ [Rule r1, r2]`) into a `Sheet`."""
    cells: list[Cell] = []
    sort_alias = {
        "Nat": "NaturalNumbers",
        "ℕ": "NaturalNumbers",
        "Int": "Integers",
        "ℤ": "Integers",
        "Rat": "Rationals",
        "ℚ": "Rationals",
        "Real": "RealNumbers",
        "ℝ": "RealNumbers",
        "Prop": "Booleans",
    }
    for idx, raw_ln in enumerate((fitch_text or "").splitlines(), start=1):
        s = raw_ln.strip()
        if not s or s.startswith(("--", "+-", "─")):
            continue
        scanned = _scan_fitch_row_line(raw_ln)
        if scanned is None:
            continue
        depth, body_raw, cite_raw = scanned

        dom_parsed = _try_parse_domain_bracket(body_raw)
        if dom_parsed is not None:
            vname, s_raw, lo_i, hi_i = dom_parsed
            c = Cell(
                id=f"d{idx}",
                depth=depth,
                role="domain",
                label=vname,
                rule="Flagged",
                domain=DomainSpec(
                    var=vname,
                    sort=sort_alias.get(s_raw, "Integers"),
                    lo=lo_i,
                    hi=hi_i,
                    num_items=min(25, max(2, hi_i - lo_i + 1)),
                ),
                hole_kind="filled",
                proved_bit=True,
            )
            c.refresh_projections()
            cells.append(c)
            continue

        parsed_role, label, formula = _split_top_level_label(body_raw)
        role: CellRole = "let" if parsed_role == "let" else "claim"

        rule = cite_raw
        refs: list[str] = []
        tactic = ""
        if ":" in cite_raw:
            r_part, t_part = cite_raw.split(":", 1)
            rule, tactic = r_part.strip(), t_part.strip()
        else:
            parts = cite_raw.split(None, 1)
            rule = parts[0] if parts else "Have"
            if len(parts) > 1:
                refs = [r.strip() for r in parts[1].split(",") if r.strip()]

        if rule.lower() in ("hypothesis", "premise", "assume"):
            role = "hypothesis"
            rule = "Hypothesis"
        elif rule.lower() == "calc":
            role = "calc"

        c = Cell(
            id=f"c{idx}",
            depth=depth,
            role=role,
            label=label,
            formula=formula,
            rule=rule,
            refs=refs,
            tactic=tactic,
            plotted=(role in ("hypothesis", "goal")),
        )
        c.refresh_projections()
        cells.append(c)

    _, goal_str = _extract_domains_and_hypotheses(theorem_signature)
    sheet = Sheet(
        theorem_name=theorem_name,
        theorem_signature=theorem_signature,
        goal_formula=goal_str,
        goal_math_json=expr_to_mathjson(goal_str) if goal_str else "Nothing",
        cells=cells,
    )
    run_all_sheet_passes(sheet)
    return sheet


# --- Pass 2: Fitch 1952 Subordinate Scope & Citation Visibility Pass ---


def pass_scope_visibility(sheet: Sheet) -> None:
    """Verify that every cited reference in row `j` belongs to an active enclosing vertical bar.

    A prior row `i < j` is accessible from row `j` iff no bar enclosing `i` was closed between
    `i` and `j`: `min_{k=i..j} cells[k].depth >= cells[i].depth`.
    """
    label_to_idx: dict[str, int] = {}
    id_to_idx: dict[str, int] = {}
    for idx, cell in enumerate(sheet.cells):
        cell.scope_error = ""
        for ref in cell.refs:
            r = ref.strip()
            if not r:
                continue
            target_idx: int | None = None
            if r in label_to_idx:
                target_idx = label_to_idx[r]
            elif r in id_to_idx:
                target_idx = id_to_idx[r]
            elif r.isdigit() and 1 <= int(r) <= idx:
                target_idx = int(r) - 1
            if target_idx is None:
                if r.isdigit():
                    cell.scope_error = f"Citation [{r}] does not precede row {idx + 1}."
                continue
            if not _is_fitch_bar_open(sheet.cells, target_idx, idx):
                cell.scope_error = (
                    f"Discharged subordinate proof: [{r}] at depth {sheet.cells[target_idx].depth} "
                    f"is closed at row {idx + 1}."
                )
        if cell.scope_error:
            cell.hole_kind = "error_hole"
            cell.proved_bit = False
        if cell.label:
            label_to_idx[cell.label] = idx
        id_to_idx[cell.id] = idx


# --- Pass 3: Hazel 3-State Hole Verification & Exact Domain Satisfaction / Counterexample Sweep ---


def _active_enclosing_cells(cells: list[Cell], upto_idx: int) -> list[Cell]:
    """Return all prior cells whose Fitch subordinate bar is still open at `upto_idx`."""
    return [cells[i] for i in range(upto_idx) if _is_fitch_bar_open(cells, i, upto_idx)]


def _unwrap_quantified_probe(mj: MathJson) -> tuple[MathJson, dict[str, list[Fraction | bool]], bool]:
    """Unwrap `ForAll(binders, body)` or `Not(ForAll(binders, body))` for direct domain probing.

    Returns `(probe_body, extra_domains, negated_universal)` where `negated_universal=True`
    means a falsifying assignment of `probe_body` is a positive witness for `¬∀ ..., body`.
    """
    core, _ = unwrap_mathjson(mj)
    neg_univ = False
    if isinstance(core, list) and len(core) == 2 and core[0] == "Not":
        inner, _ = unwrap_mathjson(core[1])
        if isinstance(inner, list) and len(inner) == 3 and inner[0] == "ForAll":
            neg_univ = True
            core = inner

    extra: dict[str, list[Fraction | bool]] = {}
    if isinstance(core, list) and len(core) == 3 and core[0] == "ForAll":
        binder_node, _ = unwrap_mathjson(core[1])
        body_node = core[2]

        def _add_binder(b: MathJson) -> None:
            bu, _ = unwrap_mathjson(b)
            if isinstance(bu, list) and len(bu) == 3 and bu[0] in ("Element", "HasType"):
                v = str(bu[1])
                s_name = str(bu[2])
                if s_name == "Booleans":
                    extra[v] = [False, True]
                else:
                    spec = DomainSpec(
                        var=v,
                        sort=s_name,
                        lo=0 if s_name == "NaturalNumbers" else -4,
                        hi=8 if s_name == "NaturalNumbers" else 4,
                        num_items=9,
                    )
                    samples = list(spec.sample_fractions())
                    if s_name == "NaturalNumbers" and Fraction(40) not in samples:
                        samples.append(Fraction(40))
                    extra[v] = samples

        if isinstance(binder_node, list) and binder_node and binder_node[0] == "Tuple":
            for item in binder_node[1:]:
                _add_binder(item)
        else:
            _add_binder(binder_node)
        return body_node, extra, neg_univ

    return mj, extra, False


def pass_domain_witnesses(sheet: Sheet) -> None:
    """Pass 2 (Semantic Refutation Pass): sets `refuted_bit` (`r`) and witnesses from exact domain evaluation."""
    for idx, cell in enumerate(sheet.cells):
        cell.refresh_projections()
        cell.vacuous_hypotheses = False

        if cell.role in ("domain", "hypothesis", "let"):
            cell.hole_kind = "error_hole" if (cell.scope_error or cell.diagnostic) else "filled"
            cell.proved_bit = cell.hole_kind == "filled"
            cell.refuted_bit = False
            cell.witness = None
            cell.counterexample = None
            continue

        if cell.scope_error or cell.diagnostic:
            cell.hole_kind = "error_hole"
            cell.proved_bit = False
        elif _is_open_hole_fields(cell.role, cell.rule, cell.tactic):
            cell.hole_kind = "empty_hole"
            cell.proved_bit = False
        else:
            cell.hole_kind = "filled"

        active = _active_enclosing_cells(sheet.cells, idx)
        domains: dict[str, list[Fraction | bool]] = {}
        let_bindings: list[tuple[str, MathJson]] = []
        hyp_exprs: list[MathJson] = []

        for ac in active:
            if ac.role == "domain" and ac.domain is not None:
                if ac.domain.sort == "Booleans":
                    domains[ac.domain.var] = [False, True]
                else:
                    domains[ac.domain.var] = list(ac.domain.sample_fractions())
            elif ac.role == "let" and ac.label:
                let_bindings.append((ac.label, ac.math_json))
            elif ac.role == "hypothesis" and ac.math_json != "Nothing":
                hyp_exprs.append(ac.math_json)

        probe_mj, extra_doms, neg_universal = _unwrap_quantified_probe(cell.math_json)
        for k, v in extra_doms.items():
            domains.setdefault(k, v)

        free_syms = collect_free_symbols(probe_mj)
        for h_mj in hyp_exprs:
            free_syms |= collect_free_symbols(h_mj)
        let_names = {ln for ln, _ in let_bindings}
        for sym in sorted(free_syms - set(domains.keys()) - let_names):
            if sym in ("P", "Q", "R", "S"):
                domains[sym] = [False, True]
            else:
                domains[sym] = [Fraction(v) for v in (0, 1, -1, 2, -2, 3, -3)]

        var_names = list(domains.keys())[:4]
        if any(s not in var_names and s not in let_names for s in collect_free_symbols(probe_mj)):
            cell.witness = None
            cell.counterexample = None
            cell.refuted_bit = False
            continue

        grids = [domains[v][:12] for v in var_names] if var_names else [[]]
        combos = itertools.product(*grids) if var_names else [()]

        w_pos: dict[str, str] | None = None
        w_neg: dict[str, str] | None = None
        any_gamma_sat = False
        untestable = False

        for combo in combos:
            env: dict[str, Fraction | bool] = {v: val for v, val in zip(var_names, combo)}
            try:
                for lname, l_mj in let_bindings:
                    env[lname] = eval_mathjson_exact(l_mj, env)
                gamma_ok = True
                for h_mj in hyp_exprs:
                    hv = eval_mathjson_exact(h_mj, env)
                    if hv is False:
                        gamma_ok = False
                        break
                if not gamma_ok:
                    continue
                any_gamma_sat = True
                val = eval_mathjson_exact(probe_mj, env)
            except UndecidableTermError:
                untestable = True
                break

            if not isinstance(val, bool):
                untestable = True
                break

            witness_dict = {k: _fmt_frac(env[k]) for k in var_names}
            if neg_universal:
                if (not val) and w_pos is None:
                    w_pos = witness_dict
                    break
            else:
                if val and w_pos is None:
                    w_pos = witness_dict
                elif (not val) and w_neg is None:
                    w_neg = witness_dict
                if w_pos is not None and w_neg is not None:
                    break

        if untestable:
            cell.witness = None
            cell.counterexample = None
            cell.refuted_bit = False
        elif neg_universal:
            cell.witness = w_pos
            cell.counterexample = None
            cell.refuted_bit = False
        else:
            cell.witness = w_pos
            cell.counterexample = w_neg
            cell.vacuous_hypotheses = bool(hyp_exprs and not any_gamma_sat)
            # Negative bit `r = 1` iff an exact counterexample exists in S_Gamma \ S_phi, OR inside an inconsistent subordinate scope (`S_Gamma = empty` -> `contradiction` when `p = 1`)
            is_false_const = unwrap_mathjson(cell.math_json)[0] == "False"
            cell.refuted_bit = (
                (w_neg is not None)
                or cell.vacuous_hypotheses
                or (cell.depth >= 1 and is_false_const and cell.proved_bit)
            )


def extract_active_rules(sheet: Sheet) -> list[dict[str, Any]]:
    """Return applicable Theory rewrite/introduction lemmas plus rules generalized from closed subproofs."""
    rules: list[dict[str, Any]] = []
    has_int = any(c.role == "domain" and c.domain and c.domain.sort != "Booleans" for c in sheet.cells)
    if has_int:
        for r in THEORY_RULES:
            if sheet.theorem_name == "sequent_am_gm" and r["id"] == "rule_am_gm":
                continue
            if sheet.theorem_name == "sequent_diff_squares" and r["id"] == "rule_diff_sq":
                continue
            rules.append(dict(r))

    # Generalize any closed subordinate block `[h : A] ... B` into an active `A -> B` rule
    i = 0
    n = len(sheet.cells)
    while i < n:
        c = sheet.cells[i]
        if c.depth >= 1 and c.role in ("hypothesis", "domain"):
            d = c.depth
            j = i
            hyps: list[Cell] = []
            flagged: list[str] = []
            last_body: Cell | None = None
            while j < n and sheet.cells[j].depth >= d:
                cj = sheet.cells[j]
                if cj.depth == d:
                    if cj.role == "domain" and cj.domain:
                        flagged.append(cj.domain.var)
                    elif cj.role == "hypothesis" and last_body is None:
                        hyps.append(cj)
                    elif (
                        cj.role in ("claim", "calc", "goal")
                        and not _is_open_hole_fields(cj.role, cj.rule, cj.tactic)
                        and cj.hole_kind != "error_hole"
                        and not cj.refuted_bit
                    ):
                        last_body = cj
                j += 1
            is_closed = j < n and sheet.cells[j].depth < d
            if is_closed and last_body is not None:
                core, _ = unwrap_mathjson(last_body.math_json)
                if not hyps and isinstance(core, list) and len(core) == 3 and core[0] == "Equal":
                    rules.append(
                        {
                            "id": f"subrule_{c.id}_{last_body.id}",
                            "label": last_body.formula,
                            "wildcards": flagged,
                            "from_math_json": core[1],
                            "to_math_json": core[2],
                            "formula": last_body.formula,
                            "lean_lemma": last_body.label or "",
                            "from_subproof": True,
                        }
                    )
                elif len(hyps) == 1:
                    imp_f = f"({hyps[0].formula}) → ({last_body.formula})"
                    rules.append(
                        {
                            "id": f"subrule_{c.id}_{last_body.id}",
                            "label": imp_f,
                            "wildcards": flagged,
                            "from_math_json": hyps[0].math_json,
                            "to_math_json": last_body.math_json,
                            "formula": imp_f,
                            "lean_lemma": "",
                            "from_subproof": True,
                        }
                    )
            i = max(i + 1, j)
        else:
            i += 1
    return rules


def extract_plot_specs(sheet: Sheet) -> dict[str, Any]:
    """Project scoped domains (numeric and Boolean) and toggled rows for the Desmos/Rich-Probe figure."""
    assign_row_plot_colors(sheet)
    domains = [c.domain.to_dict() for c in sheet.cells if c.role == "domain" and c.domain is not None]
    series_specs: list[dict[str, Any]] = []

    for c in sheet.cells:
        if not c.plotted or c.role == "domain" or c.math_json == "Nothing":
            continue
        row_color = c.plot_color or ROW_PLOT_PALETTE[0]
        series_specs.append(
            {
                "cell_id": c.id,
                "role": c.role,
                "label": c.label or c.formula,
                "color": row_color,
                "math_json": c.math_json,
                "counterexample": c.counterexample,
                "witness": c.witness,
            }
        )

    num_domains = [d for d in domains if d["sort"] != "Booleans"]
    primary_var = "x"
    if num_domains:
        d_vars = [d["var"] for d in num_domains]
        primary_var = "x" if "x" in d_vars else d_vars[-1]
    elif domains:
        primary_var = domains[0]["var"]

    return {
        "primary_var": primary_var,
        "domains": domains,
        "series": series_specs,
    }


def summarize_lattice(sheet: Sheet) -> dict[str, int]:
    counts = {"indeterminate": 0, "proved": 0, "refuted": 0, "contradiction": 0}
    for c in sheet.cells:
        if c.role in ("claim", "calc", "goal"):
            lat = c.lattice
            counts[lat] = counts.get(lat, 0) + 1
    return counts


def summarize_holes(sheet: Sheet) -> dict[str, int]:
    counts = {"empty_hole": 0, "filled": 0, "error_hole": 0}
    for c in sheet.cells:
        if c.role in ("claim", "calc", "goal"):
            counts[c.hole_kind] = counts.get(c.hole_kind, 0) + 1
    return counts


def run_all_sheet_passes(sheet: Sheet) -> None:
    """Run scope visibility, domain witness/counterexample sweep, and row color assignment."""
    pass_scope_visibility(sheet)
    pass_domain_witnesses(sheet)
    assign_row_plot_colors(sheet)


def _tokenize_sexpr_with_json(inner: str) -> list[str]:
    """Tokenize an S-expression body while keeping quoted strings and balanced `{...}` / `[...]` JSON intact."""
    tokens: list[str] = []
    n = len(inner)
    i = 0
    while i < n:
        while i < n and inner[i].isspace():
            i += 1
        if i >= n:
            break
        ch = inner[i]
        if ch in ('"', "'"):
            quote = ch
            j = i + 1
            while j < n:
                if inner[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if inner[j] == quote:
                    j += 1
                    break
                j += 1
            tokens.append(inner[i:j])
            i = j
        elif ch in ("{", "["):
            close_ch = "}" if ch == "{" else "]"
            depth = 0
            in_str: str | None = None
            j = i
            while j < n:
                c = inner[j]
                if in_str:
                    if c == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if c == in_str:
                        in_str = None
                else:
                    if c in ('"', "'"):
                        in_str = c
                    elif c == ch:
                        depth += 1
                    elif c == close_ch:
                        depth -= 1
                        if depth == 0:
                            j += 1
                            break
                j += 1
            tokens.append(inner[i:j])
            i = j
        else:
            j = i
            while j < n and not inner[j].isspace():
                j += 1
            tokens.append(inner[i:j])
            i = j
    return tokens


def parse_level2_op(raw_op: str | list[Any]) -> list[Any]:
    """Parse a JSON op array or S-expression into canonical op list."""
    if isinstance(raw_op, list):
        return raw_op
    s = (raw_op or "").strip()
    if not s:
        raise ValueError("Empty Level-2 operation")
    if s.startswith("["):
        parsed = json.loads(s)
        if not isinstance(parsed, list) or not parsed:
            raise ValueError("Expected non-empty JSON op array")
        return parsed
    if s.startswith("(") and s.endswith(")"):
        inner = s[1:-1].strip()
    else:
        inner = s
    tokens = _tokenize_sexpr_with_json(inner)
    if not tokens:
        raise ValueError("Empty S-expression op")
    out: list[Any] = []
    for idx, tok in enumerate(tokens):
        if (tok.startswith('"') and tok.endswith('"')) or (tok.startswith("'") and tok.endswith("'")):
            out.append(tok[1:-1])
        elif idx > 0 and ((tok.startswith("{") and tok.endswith("}")) or (tok.startswith("[") and tok.endswith("]"))):
            try:
                out.append(json.loads(tok))
            except Exception:
                out.append(tok)
        elif idx == 0:
            out.append(tok if tok.startswith("@") else f"@{tok}")
        elif tok.lower() == "true":
            out.append(True)
        elif tok.lower() == "false":
            out.append(False)
        else:
            num_val = parse_num_literal(tok)
            out.append(num_val if num_val is not None else tok)
    return out


def _resolve_cell_id(cells: list[Cell], selector: str) -> str | None:
    """Resolve a cell target selector by exact `id`, exact `label`, or open `'goal'` alias."""
    sel = (selector or "").strip()
    if not sel:
        return None
    for c in cells:
        if c.id == sel:
            return c.id
    for c in cells:
        if c.label and c.label == sel:
            return c.id
    if sel == "goal":
        for c in reversed(cells):
            if c.role == "goal" and _is_open_hole_fields(c.role, c.rule, c.tactic):
                return c.id
        for c in reversed(cells):
            if c.role == "goal":
                return c.id
    return None


def _insert_pos_before_open_goal(cells: list[Cell]) -> int:
    """Insert intermediate steps before a trailing open `role == 'goal'` hole rather than after `sorry`."""
    if cells and cells[-1].role == "goal" and _is_open_hole_fields(cells[-1].role, cells[-1].rule, cells[-1].tactic):
        return len(cells) - 1
    return len(cells)


def reduce_sheet(sheet: Sheet, raw_op: list[Any] | str) -> Sheet:
    """Pure state-machine transition `reduce(Sheet, Op) -> Sheet'`."""
    op = parse_level2_op(raw_op)
    tag = str(op[0]).lower()
    if not tag.startswith("@"):
        tag = f"@{tag}"
    next_cells = [Cell.from_dict(c.to_dict()) for c in sheet.cells]
    for c in next_cells:
        if c.role in ("claim", "calc", "goal"):
            c.proved_bit = False
        c.diagnostic = ""
        c.reflection_note = ""

    next_sheet = Sheet(
        theorem_name=sheet.theorem_name,
        theorem_signature=sheet.theorem_signature,
        goal_formula=sheet.goal_formula,
        goal_math_json=sheet.goal_math_json,
        cells=next_cells,
        last_op=op,
        reflection_log="",
    )

    if tag == "@sheet" and len(op) >= 2 and isinstance(op[1], list):
        locked_headers = [c for c in next_sheet.cells if c.depth == 0 and c.role in ("domain", "hypothesis")]
        incoming = [Cell.from_dict(item) for item in op[1] if isinstance(item, dict)]
        incoming_ids = {c.id for c in incoming}
        preserved = [h for h in locked_headers if h.id not in incoming_ids]
        # Allow `@sheet` to preserve toggled `plotted` state on locked depth-0 hypotheses
        incoming_by_id = {c.id: c for c in incoming}
        merged_headers: list[Cell] = []
        for h in locked_headers:
            if h.id in incoming_by_id:
                h.plotted = incoming_by_id[h.id].plotted
            merged_headers.append(h)
        non_header_incoming = [
            c
            for c in incoming
            if not (c.depth == 0 and c.role in ("domain", "hypothesis") and c.id in {x.id for x in locked_headers})
        ]
        next_sheet.cells = (
            merged_headers if len(merged_headers) >= len(preserved) else preserved
        ) + non_header_incoming

    elif tag == "@add":
        payload = op[1] if len(op) > 1 and isinstance(op[1], dict) else {}
        if not payload and len(op) >= 3:
            payload = {
                "role": str(op[1]),
                "formula": str(op[2]),
                "rule": str(op[3]) if len(op) > 3 else "Have",
                "tactic": str(op[4]) if len(op) > 4 else "omega",
            }
        new_id = str(payload.get("id") or f"c{len(next_sheet.cells) + 1}")
        cell = Cell.from_dict({"id": new_id, "plotted": bool(payload.get("plotted", True)), **payload})
        insert_after = payload.get("after_id")
        # Hole-targeted discharge: filling a `goal` or proving the exact open `goal` formula fills that hole in-place
        open_goal_match = next(
            (
                g
                for g in reversed(next_sheet.cells)
                if g.role == "goal"
                and _is_open_hole_fields(g.role, g.rule, g.tactic)
                and (
                    cell.role == "goal"
                    or (
                        not _is_open_hole_fields(cell.role, cell.rule, cell.tactic)
                        and g.depth == cell.depth
                        and g.math_json != "Nothing"
                        and g.math_json == cell.math_json
                    )
                )
            ),
            None,
        )
        if open_goal_match is not None and not insert_after:
            open_goal_match.rule = cell.rule
            open_goal_match.tactic = cell.tactic
            if cell.refs:
                open_goal_match.refs = list(cell.refs)
            if cell.label and not open_goal_match.label:
                open_goal_match.label = cell.label
            open_goal_match.refresh_projections()
        elif insert_after:
            resolved_after = _resolve_cell_id(next_sheet.cells, str(insert_after))
            pos = next(
                (i + 1 for i, x in enumerate(next_sheet.cells) if x.id == resolved_after),
                len(next_sheet.cells),
            )
            next_sheet.cells.insert(pos, cell)
        elif cell.role != "goal":
            next_sheet.cells.insert(_insert_pos_before_open_goal(next_sheet.cells), cell)
        else:
            next_sheet.cells.append(cell)

    elif tag == "@edit" and len(op) >= 3:
        resolved_id = _resolve_cell_id(next_sheet.cells, str(op[1]))
        if isinstance(op[2], dict):
            updates: dict[str, Any] = op[2]
        elif len(op) >= 5:
            updates = {"formula": str(op[2]), "rule": str(op[3]), "tactic": str(op[4])}
        elif len(op) == 4:
            updates = {"rule": str(op[2]), "tactic": str(op[3])}
        else:
            updates = {"formula": str(op[2])}
        for c in next_sheet.cells:
            if resolved_id is not None and c.id == resolved_id:
                for k, v in updates.items():
                    if k == "formula":
                        c.formula = str(v)
                    elif k == "label":
                        c.label = str(v)
                    elif k == "rule":
                        c.rule = str(v)
                    elif k == "tactic":
                        c.tactic = str(v)
                    elif k == "plotted":
                        c.plotted = bool(v)
                    elif k == "role" and v in ("domain", "hypothesis", "let", "claim", "calc", "goal"):
                        c.role = v
                    elif k == "refs" and isinstance(v, list):
                        c.refs = [str(x) for x in v]
                    elif k == "depth":
                        c.depth = max(0, int(v))
                c.refresh_projections()
                break

    elif tag == "@delete" and len(op) >= 2:
        resolved_id = _resolve_cell_id(next_sheet.cells, str(op[1]))
        next_sheet.cells = [
            c
            for c in next_sheet.cells
            if not (
                resolved_id is not None
                and c.id == resolved_id
                and not (c.depth == 0 and c.role in ("domain", "hypothesis"))
            )
        ]

    elif tag == "@indent" and len(op) >= 3:
        resolved_id = _resolve_cell_id(next_sheet.cells, str(op[1]))
        delta = int(op[2])
        for c in next_sheet.cells:
            if (
                resolved_id is not None
                and c.id == resolved_id
                and not (c.depth == 0 and c.role in ("domain", "hypothesis"))
            ):
                c.depth = max(0, min(6, c.depth + delta))
                break

    elif tag == "@intro":
        target_sel = str(op[1]) if len(op) > 1 else "goal"
        resolved_id = _resolve_cell_id(next_sheet.cells, target_sel)
        hyp_label = str(op[2]).strip() if len(op) > 2 and str(op[2]).strip() else ""
        for idx, c in enumerate(next_sheet.cells):
            if resolved_id is None or c.id != resolved_id:
                continue
            core_u, _ = unwrap_mathjson(c.math_json)
            if not isinstance(core_u, list) or not core_u:
                break
            head = str(core_u[0])
            sub_d = c.depth + 1
            used_labels = {x.label for x in next_sheet.cells if x.label}
            if not hyp_label or hyp_label in used_labels:
                n_lbl = sum(1 for x in next_sheet.cells if x.role != "domain")
                while f"h{n_lbl}" in used_labels:
                    n_lbl += 1
                hyp_label = f"h{n_lbl}"
            if head == "Implies" and len(core_u) == 3:
                ant_s = mathjson_to_lean(core_u[1])
                con_s = mathjson_to_lean(core_u[2])
                hyp_cell = Cell(
                    id=f"h_{c.id}_{len(next_sheet.cells)}",
                    depth=sub_d,
                    role="hypothesis",
                    label=hyp_label,
                    formula=ant_s,
                    rule="Hypothesis",
                    plotted=True,
                    hole_kind="filled",
                    proved_bit=True,
                )
                hyp_cell.refresh_projections()
                goal_cell = Cell(
                    id=f"g_{c.id}_{len(next_sheet.cells)}",
                    depth=sub_d,
                    role="goal",
                    formula=con_s,
                    rule="?",
                    tactic="sorry",
                    plotted=True,
                    hole_kind="empty_hole",
                )
                goal_cell.refresh_projections()
                next_sheet.cells[idx : idx + 1] = [hyp_cell, goal_cell]
            elif head == "Not" and len(core_u) == 2:
                inner_u, _ = unwrap_mathjson(core_u[1])
                is_quant = isinstance(inner_u, list) and inner_u and str(inner_u[0]) in ("ForAll", "Exists")
                ant_s = mathjson_to_lean(core_u[1])
                hyp_cell = Cell(
                    id=f"h_{c.id}_{len(next_sheet.cells)}",
                    depth=sub_d,
                    role="hypothesis",
                    label=hyp_label,
                    formula=ant_s,
                    rule="ByContra" if is_quant else "Hypothesis",
                    plotted=True,
                    hole_kind="filled",
                    proved_bit=True,
                )
                hyp_cell.refresh_projections()
                goal_cell = Cell(
                    id=f"g_{c.id}_{len(next_sheet.cells)}",
                    depth=sub_d,
                    role="goal",
                    formula="False",
                    rule="?",
                    tactic="sorry",
                    plotted=True,
                    hole_kind="empty_hole",
                )
                goal_cell.refresh_projections()
                next_sheet.cells[idx : idx + 1] = [hyp_cell, goal_cell]
            break

    elif tag == "@subproof":
        hyp_formula = str(op[1]) if len(op) > 1 else "P"
        base_depth = int(op[2]) if len(op) > 2 else 1
        idx_base = len(next_sheet.cells) + 1
        hyp = Cell(
            id=f"a{idx_base}",
            depth=max(1, base_depth),
            role="hypothesis",
            label=f"h{idx_base}",
            formula=hyp_formula,
            rule="Hypothesis",
            plotted=True,
            hole_kind="filled",
            proved_bit=True,
        )
        step = Cell(
            id=f"c{idx_base + 1}",
            depth=max(1, base_depth),
            role="goal",
            formula=sheet.goal_formula or "",
            rule="?",
            tactic="sorry",
            plotted=True,
            hole_kind="empty_hole",
        )
        pos = _insert_pos_before_open_goal(next_sheet.cells)
        next_sheet.cells[pos:pos] = [hyp, step]

    elif tag == "@domain" and len(op) >= 4:
        vname = str(op[1])
        if isinstance(op[2], str) and not str(op[2]).lstrip("-").isdigit():
            sort_s = str(op[2])
            lo_i = int(op[3])
            hi_i = int(op[4]) if len(op) > 4 else lo_i + 8
            n_i = int(op[5]) if len(op) > 5 else min(25, max(2, hi_i - lo_i + 1))
        else:
            sort_s = "Integers"
            lo_i = int(op[2])
            hi_i = int(op[3])
            n_i = int(op[4]) if len(op) > 4 else min(25, max(2, hi_i - lo_i + 1))
        updated = False
        for c in next_sheet.cells:
            if c.role == "domain" and c.domain and c.domain.var == vname:
                c.domain = DomainSpec(
                    var=vname, sort=c.domain.sort if sort_s == "Integers" else sort_s, lo=lo_i, hi=hi_i, num_items=n_i
                )
                c.refresh_projections()
                updated = True
                break
        if not updated:
            dc = Cell(
                id=f"d_{vname}",
                depth=0,
                role="domain",
                label=vname,
                rule="Flagged",
                domain=DomainSpec(var=vname, sort=sort_s, lo=lo_i, hi=hi_i, num_items=n_i),
                hole_kind="filled",
                proved_bit=True,
            )
            dc.refresh_projections()
            next_sheet.cells.insert(0, dc)

    elif tag == "@plot" and len(op) >= 2:
        raw_targets = [str(x) for x in op[1]] if isinstance(op[1], list) else [str(op[1])]
        target_set = {rid for t in raw_targets if (rid := _resolve_cell_id(next_sheet.cells, t)) is not None}
        explicit_val = bool(op[2]) if len(op) > 2 else None
        for c in next_sheet.cells:
            if c.id in target_set:
                c.plotted = explicit_val if explicit_val is not None else (not c.plotted)

    elif tag in ("@negate", "@invert") and len(op) >= 2:
        run_all_sheet_passes(next_sheet)
        resolved_id = _resolve_cell_id(next_sheet.cells, str(op[1]))
        for c in next_sheet.cells:
            if resolved_id is None or c.id != resolved_id:
                continue
            if c.counterexample is not None and c.witness is not None:
                msg = (
                    f"Row {c.label or c.id} has counterexample {c.counterexample} (refuting universal closure ∀) "
                    f"while also holding at {c.witness}. Pointwise negation would fail at {c.witness}; "
                    "open a ¬I subordinate proof instantiating the counterexample, or strengthen an enclosing hypothesis."
                )
                c.reflection_note = msg
                next_sheet.reflection_log = msg
                return next_sheet
            if c.counterexample is not None and c.witness is None:
                inv_mj = negate_mathjson(c.math_json)
                inv_formula = mathjson_to_lean(inv_mj)
                witness_note = f"Counterexample at {c.counterexample}; negated constructively."
                c.formula = inv_formula
                c.tactic = "first | omega | grind"
                c.reflection_note = witness_note
                next_sheet.reflection_log = witness_note
                c.refresh_projections()
                break
            msg = f"Row {c.label or c.id} has no domain counterexample to negate."
            c.reflection_note = msg
            next_sheet.reflection_log = msg
            return next_sheet

    elif tag == "@lean" and len(op) >= 2:
        rebuilt = lean_to_sheet(
            str(op[1]),
            theorem_name=sheet.theorem_name,
            theorem_signature=sheet.theorem_signature,
        )
        rebuilt.last_op = op
        return rebuilt

    elif tag == "@fitch" and len(op) >= 2:
        rebuilt = parse_homoiconic_fitch(
            str(op[1]),
            theorem_name=sheet.theorem_name,
            theorem_signature=sheet.theorem_signature,
        )
        rebuilt.last_op = op
        return rebuilt

    else:
        raise ValueError(f"Unsupported sheet operation: {op!r}")

    run_all_sheet_passes(next_sheet)
    return next_sheet


def mark_sheet_kernel_verified(
    sheet: Sheet,
    *,
    error_fitch_ids: set[str] | None = None,
    error_messages: dict[str, str] | None = None,
    full_verified: bool = False,
) -> None:
    """Pass 3 (Syntactic Lean Kernel Pass): sets `proved_bit` (`p`) and orthogonal `hole_kind` / `diagnostic`."""
    errs = error_fitch_ids or set()
    msgs = error_messages or {}
    for c in sheet.cells:
        if c.id in msgs:
            c.diagnostic = msgs[c.id]
        if c.role in ("domain", "hypothesis", "let"):
            is_err = (c.id in errs) or bool(c.scope_error)
            c.hole_kind = "error_hole" if is_err else "filled"
            c.proved_bit = not is_err
            continue
        if c.id in errs or c.scope_error:
            c.hole_kind = "error_hole"
            c.proved_bit = False
        elif _is_open_hole_fields(c.role, c.rule, c.tactic):
            c.hole_kind = "empty_hole"
            c.proved_bit = False
        elif full_verified:
            c.hole_kind = "filled"
            c.proved_bit = True
            # Deriving `⊥` (`False`) inside a subordinate `¬I` / `by_contra` bar reaches `(1, 1) = contradiction`!
            if c.depth >= 1 and unwrap_mathjson(c.math_json)[0] == "False":
                c.refuted_bit = True
        else:
            c.hole_kind = "filled"
            c.proved_bit = True
            if c.depth >= 1 and unwrap_mathjson(c.math_json)[0] == "False":
                c.refuted_bit = True


def merge_sheet_lattice(
    existing_sheet: dict[str, Any] | None,
    incoming_sheet: dict[str, Any],
) -> dict[str, Any]:
    """CvRDT componentwise `(p1 | p2, r1 | r2)` join across matching cell IDs in two Sheet snapshots."""
    if not isinstance(incoming_sheet, dict):
        return incoming_sheet
    old_cells = (
        {str(c["id"]): c for c in (existing_sheet.get("cells") or []) if isinstance(c, dict) and c.get("id")}
        if isinstance(existing_sheet, dict)
        else {}
    )
    inc_cells = {str(c["id"]): c for c in (incoming_sheet.get("cells") or []) if isinstance(c, dict) and c.get("id")}
    merged = Sheet.from_dict(incoming_sheet)
    for c in merged.cells:
        inc = inc_cells.get(c.id) or {}
        prev = old_cells.get(c.id) or {}
        if inc.get("hole_kind") == "error_hole":
            c.hole_kind = "error_hole"
        if inc.get("diagnostic"):
            c.diagnostic = str(inc["diagnostic"])
        if c.hole_kind != "error_hole" and not _is_open_hole_fields(c.role, c.rule, c.tactic):
            c.proved_bit = bool(c.proved_bit or inc.get("proved_bit") or prev.get("proved_bit"))
        c.refuted_bit = bool(c.refuted_bit or inc.get("refuted_bit") or prev.get("refuted_bit"))
        for src in (inc, prev):
            if c.witness is None and isinstance(src.get("witness"), dict):
                c.witness = dict(src["witness"])
            if c.counterexample is None and isinstance(src.get("counterexample"), dict):
                c.counterexample = dict(src["counterexample"])
    return merged.to_dict()

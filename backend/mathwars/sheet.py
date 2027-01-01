"""Flat Fitch derivation reducer with Curry-Howard typed holes, exact rational witnesses, and rule extraction."""

from __future__ import annotations

import itertools
import json
import re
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
from .mathjson import (
    MathJson,
    UndecidableTermError,
    collect_free_symbols,
    eval_mathjson_exact,
    expr_to_mathjson,
    mathjson_to_latex,
    mathjson_to_lean,
    negate_mathjson,
    unwrap_mathjson,
)

CellRole = Literal["domain", "hypothesis", "let", "claim", "calc", "goal"]
JudgmentStatus = Literal["proved", "refuted", "undecided", "undecidable"]

STATUS_LABELS: dict[str, str] = {
    "proved": "Proved",
    "refuted": "Refuted",
    "undecided": "Undecided",
    "undecidable": "Undecidable from Γ",
}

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


@dataclass
class DomainSpec:
    """Fitch 1952 flagged variable `[x : Sort in lo..hi]`."""

    var: str
    sort: str = "Integers"  # "NaturalNumbers" | "Integers" | "Rationals" | "RealNumbers"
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
            # Always include 0, 1, 40 when Nat (catches boundary & Euler-type cases cleanly)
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
    domain: DomainSpec | None = None
    math_json: MathJson = "Nothing"
    latex: str = ""
    status: JudgmentStatus = "undecided"
    w_pos: dict[str, str] | None = None
    w_neg: dict[str, str] | None = None
    scope_error: str = ""
    reflection_note: str = ""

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
            # Calc continuation `_ = rhs` -> parse rhs or keep relation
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
            "domain": self.domain.to_dict() if self.domain else None,
            "status": self.status,
            "status_label": STATUS_LABELS.get(self.status, "Undecided"),
            "w_pos": self.w_pos,
            "w_neg": self.w_neg,
            "scope_error": self.scope_error,
            "reflection_note": self.reflection_note,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Cell:
        dom = DomainSpec.from_dict(data["domain"]) if isinstance(data.get("domain"), dict) else None
        raw_st = data.get("status")
        if raw_st not in ("proved", "refuted", "undecided", "undecidable"):
            legacy = {"T": "proved", "F": "refuted", "B": "undecidable", "N": "undecided"}
            raw_st = legacy.get(str(data.get("val4") or "N"), "undecided")
        c = cls(
            id=str(data.get("id") or "c0"),
            depth=max(0, int(data.get("depth", 0))),
            role=data.get("role") or "claim",
            label=str(data.get("label") or ""),
            formula=str(data.get("formula") or ""),
            rule=str(data.get("rule") or "Have"),
            refs=[str(r) for r in (data.get("refs") or ())],
            tactic=str(data.get("tactic") or ""),
            plotted=bool(data.get("plotted", False)),
            domain=dom,
            status=raw_st,
            w_pos=dict(data["w_pos"]) if isinstance(data.get("w_pos"), dict) else None,
            w_neg=dict(data["w_neg"]) if isinstance(data.get("w_neg"), dict) else None,
            scope_error=str(data.get("scope_error") or ""),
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
            "status_summary": summarize_status(self),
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

_SIG_BINDER_RE = re.compile(r"[\(\{]([^()\{\}:]+?)\s*:\s*([^()\{\}]+?)[\)\}]")


def _extract_domains_and_hypotheses(signature: str) -> tuple[list[Cell], str]:
    """Decompose Lean theorem binders into Fitch 1952 Flagged `domain` cells vs `hypothesis` cells."""
    s = (signature or "").strip()
    depth = 0
    goal_colon = -1
    for idx, ch in enumerate(s):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            goal_colon = idx
            break
    binders_str = s[:goal_colon] if goal_colon >= 0 else ""
    goal_str = s[goal_colon + 1 :].strip() if goal_colon >= 0 else s
    goal_str = re.sub(r":=\s*by.*$", "", goal_str).strip()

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
    for m in _SIG_BINDER_RE.finditer(binders_str):
        names = [n.strip() for n in m.group(1).split() if n.strip()]
        typ = m.group(2).strip()
        if typ in sort_map:
            sort_name, lo, hi, n_items = sort_map[typ]
            for nm in names:
                d_idx += 1
                c = Cell(
                    id=f"d{d_idx}",
                    depth=0,
                    role="domain",
                    label=nm,
                    rule="Flagged",
                    domain=DomainSpec(var=nm, sort=sort_name, lo=lo, hi=hi, num_items=n_items),
                    status="proved",
                )
                c.refresh_projections()
                cells.append(c)
        else:
            for nm in names:
                h_idx += 1
                c = Cell(
                    id=f"h{h_idx}",
                    depth=0,
                    role="hypothesis",
                    label=nm,
                    formula=typ,
                    rule="Hypothesis",
                    status="proved",
                )
                c.refresh_projections()
                cells.append(c)
    return cells, goal_str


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
            status="undecided",
        )
        goal_cell.refresh_projections()
        out.append(goal_cell)

    has_num_domain = any(c.role == "domain" and c.domain and c.domain.sort != "Booleans" for c in out)
    if has_num_domain and not any(c.plotted for c in out):
        for c in out:
            if c.role in ("let", "claim", "goal") and collect_free_symbols(c.math_json):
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
    """Parse a Lean 4 tactic script directly into a 4VL-evaluated homoiconic `Sheet`."""
    fitch_root = lean_to_fitch(tactic_body, theorem_signature=theorem_signature)
    return fitch_scope_to_sheet(
        fitch_root,
        theorem_name=theorem_name,
        theorem_signature=theorem_signature,
    )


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
        while len(stack) - 1 < target_depth:
            sub = FitchScope(
                id=f"s_{c.id}",
                kind="by_contra" if c.rule.lower() == "bycontra" else "subproof",
                title="Subordinate Proof",
                assumptions=[],
                items=[],
            )
            stack[-1].items.append(sub)
            stack.append(sub)

        cur = stack[-1]
        if c.role == "hypothesis" and len(cur.items) == 0:
            cur.assumptions.append(
                FitchLine(
                    id=c.id,
                    label=c.label,
                    formula=c.formula,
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
            cur.items.append(
                FitchLine(
                    id=c.id,
                    label=lhs_lbl,
                    formula=f"{lhs_lbl} = {c.formula}" if "=" not in c.formula else c.formula,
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
                formula=c.formula,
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


_FITCH_LINE_RE = re.compile(r"^\s*(?:\d+\s+)?((?:\|\s*)+)(.+?)(?:\s+\[([^\]]+)\])?\s*$")
_DOMAIN_CELL_RE = re.compile(r"^\[([A-Za-z_][A-Za-z0-9_']*)\s*:\s*([A-Za-zℕℤℚℝ]+)\s*(?:∈|in)\s*(-?\d+)\.\.(-?\d+)\]$")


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
        m = _FITCH_LINE_RE.match(raw_ln)
        if not m:
            continue
        bars_str, body_raw, cite_raw = m.group(1), m.group(2).strip(), (m.group(3) or "Have").strip()
        depth = max(0, bars_str.count("|") - 1)

        m_dom = _DOMAIN_CELL_RE.match(body_raw)
        if m_dom:
            vname, s_raw, lo_s, hi_s = m_dom.group(1), m_dom.group(2), m_dom.group(3), m_dom.group(4)
            lo_i, hi_i = int(lo_s), int(hi_s)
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
            )
            c.refresh_projections()
            cells.append(c)
            continue

        label = ""
        role: CellRole = "claim"
        formula = body_raw
        if ":=" in body_raw:
            lhs, rhs = body_raw.split(":=", 1)
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", lhs.strip()):
                label = lhs.strip()
                formula = rhs.strip()
                role = "let"
        elif ":" in body_raw:
            lhs, rhs = body_raw.split(":", 1)
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", lhs.strip()):
                label = lhs.strip()
                formula = rhs.strip()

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
                # Could be a prelude theorem like `MathWars.int_am_gm`; only flag local line indices
                if r.isdigit():
                    cell.scope_error = f"Citation [{r}] does not precede row {idx + 1}."
                continue
            min_depth = min(sheet.cells[k].depth for k in range(target_idx, idx + 1))
            if min_depth < sheet.cells[target_idx].depth:
                cell.scope_error = (
                    f"Discharged subordinate proof: [{r}] at depth {sheet.cells[target_idx].depth} "
                    f"is closed at row {idx + 1}."
                )
        if cell.label:
            label_to_idx[cell.label] = idx
        id_to_idx[cell.id] = idx


# --- Pass 3: Constructive Curry-Howard & Exact Domain Witness Sweep ---


def _active_enclosing_cells(cells: list[Cell], upto_idx: int) -> list[Cell]:
    """Return all prior cells whose Fitch subordinate bar is still open at `upto_idx`."""
    active: list[Cell] = []
    for i in range(upto_idx):
        min_d = min(cells[k].depth for k in range(i, upto_idx + 1))
        if min_d >= cells[i].depth:
            active.append(cells[i])
    return active


def pass_domain_witnesses(sheet: Sheet) -> None:
    """Evaluate open claims/goals over active scope domains in exact rational arithmetic."""
    for idx, cell in enumerate(sheet.cells):
        cell.refresh_projections()
        if cell.role in ("domain", "hypothesis"):
            cell.status = "proved"
            cell.w_pos = None
            cell.w_neg = None
            continue
        if cell.role == "let":
            cell.status = "undecided"
            cell.w_pos = None
            cell.w_neg = None
            continue
        if cell.status == "proved" and not cell.scope_error:
            continue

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

        free_syms = collect_free_symbols(cell.math_json)
        for h_mj in hyp_exprs:
            free_syms |= collect_free_symbols(h_mj)
        let_names = {ln for ln, _ in let_bindings}
        for sym in sorted(free_syms - set(domains.keys()) - let_names):
            if sym in ("P", "Q", "R", "S"):
                domains[sym] = [False, True]
            else:
                domains[sym] = [Fraction(v) for v in (0, 1, -1, 2, -2, 3, -3)]

        var_names = list(domains.keys())[:4]
        if any(s not in var_names and s not in let_names for s in collect_free_symbols(cell.math_json)):
            cell.status = "undecided"
            cell.w_pos = None
            cell.w_neg = None
            continue

        grids = [domains[v][:9] for v in var_names] if var_names else [[]]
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
                val = eval_mathjson_exact(cell.math_json, env)
            except UndecidableTermError:
                untestable = True
                break

            if not isinstance(val, bool):
                untestable = True
                break

            witness = {k: _fmt_frac(env[k]) for k in var_names}
            if val and w_pos is None:
                w_pos = witness
            elif (not val) and w_neg is None:
                w_neg = witness

            if w_pos is not None and w_neg is not None:
                break

        cell.w_pos = w_pos
        cell.w_neg = w_neg

        if untestable:
            cell.status = "undecided"
        elif hyp_exprs and not any_gamma_sat:
            cell.status = "undecidable"
        elif w_neg is not None and w_pos is None:
            cell.status = "refuted"
        elif w_neg is not None and w_pos is not None:
            cell.status = "undecidable"
        else:
            cell.status = "undecided"


def extract_active_rules(sheet: Sheet) -> list[dict[str, Any]]:
    """Return applicable Theory rewrite/introduction lemmas plus rules generalized from closed subproofs."""
    rules: list[dict[str, Any]] = []
    has_int = any(c.role == "domain" and c.domain and c.domain.sort != "Booleans" for c in sheet.cells)
    if has_int:
        for r in THEORY_RULES:
            # Avoid offering the exact goal theorem itself as a 1-step trivial lemma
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
                    elif cj.role in ("claim", "calc", "goal") and cj.rule != "?":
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
    """Project scoped domains and quantitative formulas for domain plotting."""
    domains = [
        c.domain.to_dict() for c in sheet.cells if c.role == "domain" and c.domain and c.domain.sort != "Booleans"
    ]
    series_specs: list[dict[str, Any]] = []
    palette = ("#38bdf8", "#f472b6", "#34d399", "#fbbf24")
    color_idx = 0

    for c in sheet.cells:
        if not c.plotted or c.math_json == "Nothing":
            continue
        core, _ = unwrap_mathjson(c.math_json)
        if (
            isinstance(core, list)
            and len(core) == 3
            and core[0] in ("Equal", "NotEqual", "Less", "LessEqual", "Greater", "GreaterEqual")
        ):
            series_specs.append(
                {
                    "cell_id": c.id,
                    "label": f"{c.label or c.id} (LHS)",
                    "color": palette[color_idx % len(palette)],
                    "math_json": core[1],
                    "w_neg": c.w_neg,
                    "w_pos": c.w_pos,
                }
            )
            color_idx += 1
            series_specs.append(
                {
                    "cell_id": c.id,
                    "label": f"{c.label or c.id} (RHS)",
                    "color": palette[color_idx % len(palette)],
                    "math_json": core[2],
                    "w_neg": None,
                    "w_pos": None,
                }
            )
            color_idx += 1
        else:
            series_specs.append(
                {
                    "cell_id": c.id,
                    "label": c.label or c.formula,
                    "color": palette[color_idx % len(palette)],
                    "math_json": c.math_json,
                    "w_neg": c.w_neg,
                    "w_pos": c.w_pos,
                }
            )
            color_idx += 1

    primary_var = "x"
    if domains:
        d_vars = [d["var"] for d in domains]
        primary_var = "x" if "x" in d_vars else d_vars[-1]

    return {
        "primary_var": primary_var,
        "domains": domains,
        "series": series_specs,
    }


def summarize_status(sheet: Sheet) -> dict[str, int]:
    counts = {"proved": 0, "refuted": 0, "undecided": 0, "undecidable": 0}
    for c in sheet.cells:
        if c.role in ("claim", "calc", "goal"):
            counts[c.status] = counts.get(c.status, 0) + 1
    return counts


def run_all_sheet_passes(sheet: Sheet) -> None:
    """Run scope visibility and exact domain witness passes over the flat `Sheet` array."""
    pass_scope_visibility(sheet)
    pass_domain_witnesses(sheet)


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
    # Tokenize S-expression preserving quoted strings
    tokens = re.findall(r'"[^"]*"|\'[^\']*\'|\S+', inner)
    if not tokens:
        raise ValueError("Empty S-expression op")
    out: list[Any] = []
    for idx, tok in enumerate(tokens):
        if (tok.startswith('"') and tok.endswith('"')) or (tok.startswith("'") and tok.endswith("'")):
            out.append(tok[1:-1])
        elif idx == 0:
            out.append(tok if tok.startswith("@") else f"@{tok}")
        elif tok.lower() == "true":
            out.append(True)
        elif tok.lower() == "false":
            out.append(False)
        elif re.match(r"^-?\d+$", tok):
            out.append(int(tok))
        elif re.match(r"^-?\d+\.\d+$", tok):
            out.append(float(tok))
        else:
            out.append(tok)
    return out


def reduce_sheet(sheet: Sheet, raw_op: str | list[Any]) -> Sheet:
    """Pure state-machine transition `reduce(Sheet, Op) -> Sheet'`."""
    op = parse_level2_op(raw_op)
    tag = str(op[0]).lower()
    if not tag.startswith("@"):
        tag = f"@{tag}"
    next_cells = [Cell.from_dict(c.to_dict()) for c in sheet.cells]
    for c in next_cells:
        if c.role in ("claim", "calc", "goal"):
            c.status = "undecided"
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
        # Atomic declarative-drag / structural transition replacement of cells
        locked_headers = [
            c for c in next_sheet.cells if c.depth == 0 and c.role in ("domain", "hypothesis")
        ]
        incoming = [Cell.from_dict(item) for item in op[1] if isinstance(item, dict)]
        incoming_ids = {c.id for c in incoming}
        preserved = [h for h in locked_headers if h.id not in incoming_ids]
        next_sheet.cells = preserved + incoming

    elif tag == "@add":
        # `["@add", {"depth": 0, "role": "claim", "label": "h1", "formula": "...", "rule": "Have", "tactic": "omega"}]`
        payload = op[1] if len(op) > 1 and isinstance(op[1], dict) else {}
        if not payload and len(op) >= 3:
            payload = {
                "role": str(op[1]),
                "formula": str(op[2]),
                "rule": str(op[3]) if len(op) > 3 else "Have",
                "tactic": str(op[4]) if len(op) > 4 else "omega",
            }
        new_id = str(payload.get("id") or f"c{len(next_sheet.cells) + 1}")
        cell = Cell.from_dict({"id": new_id, **payload})
        insert_after = payload.get("after_id")
        if insert_after:
            pos = next((i + 1 for i, x in enumerate(next_sheet.cells) if x.id == insert_after), len(next_sheet.cells))
            next_sheet.cells.insert(pos, cell)
        else:
            next_sheet.cells.append(cell)

    elif tag == "@edit" and len(op) >= 3:
        target_id = str(op[1])
        updates = op[2] if isinstance(op[2], dict) else {"formula": str(op[2])}
        for c in next_sheet.cells:
            if c.id == target_id:
                for k, v in updates.items():
                    if k == "formula":
                        c.formula = str(v)
                    elif k == "label":
                        c.label = str(v)
                    elif k == "rule":
                        c.rule = str(v)
                    elif k == "tactic":
                        c.tactic = str(v)
                    elif k == "role" and v in ("domain", "hypothesis", "let", "claim", "calc", "goal"):
                        c.role = v
                    elif k == "refs" and isinstance(v, list):
                        c.refs = [str(x) for x in v]
                    elif k == "depth":
                        c.depth = max(0, int(v))
                c.refresh_projections()
                break

    elif tag == "@delete" and len(op) >= 2:
        target_id = str(op[1])
        next_sheet.cells = [
            c
            for c in next_sheet.cells
            if not (c.id == target_id and not (c.depth == 0 and c.role in ("domain", "hypothesis")))
        ]

    elif tag == "@indent" and len(op) >= 3:
        target_id = str(op[1])
        delta = int(op[2])
        for c in next_sheet.cells:
            if c.id == target_id and not (c.depth == 0 and c.role in ("domain", "hypothesis")):
                c.depth = max(0, min(6, c.depth + delta))
                break

    elif tag == "@subproof":
        # Open a Fitch 1952 subordinate proof block `[Assume h : P | goal]`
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
        )
        step = Cell(
            id=f"c{idx_base + 1}",
            depth=max(1, base_depth),
            role="goal",
            formula=sheet.goal_formula or "",
            rule="Exact",
            tactic="assumption",
        )
        next_sheet.cells.extend([hyp, step])

    elif tag == "@domain" and len(op) >= 4:
        # `["@domain", "a", -5, 5, 21]` or `["@domain", "a", "Integers", -5, 5, 21]`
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
            )
            dc.refresh_projections()
            next_sheet.cells.insert(0, dc)

    elif tag == "@plot" and len(op) >= 2:
        target_id = str(op[1])
        for c in next_sheet.cells:
            if c.id == target_id:
                c.plotted = bool(op[2]) if len(op) > 2 else (not c.plotted)
                break

    elif tag in ("@negate", "@invert") and len(op) >= 2:
        run_all_sheet_passes(next_sheet)
        target_id = str(op[1])
        for c in next_sheet.cells:
            if c.id != target_id:
                continue
            if c.status == "undecidable":
                msg = (
                    f"Cannot negate Undecidable row {c.label or c.id}: "
                    f"holds at {c.w_pos} and fails at {c.w_neg} under current assumptions Γ. "
                    "Negating it would still fail at the positive witness; strengthen an enclosing hypothesis instead."
                )
                c.reflection_note = msg
                next_sheet.reflection_log = msg
                return next_sheet
            if c.status == "refuted":
                inv_mj = negate_mathjson(c.math_json)
                inv_formula = mathjson_to_lean(inv_mj)
                witness_note = f"Refuted at {c.w_neg}; negated constructively."
                c.formula = inv_formula
                c.tactic = "omega"
                c.reflection_note = witness_note
                next_sheet.reflection_log = witness_note
                c.refresh_projections()
                break
            msg = f"Row {c.label or c.id} is {STATUS_LABELS.get(c.status, c.status)}; negation applies only to Refuted claims."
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
    sheet: Sheet, *, error_fitch_ids: set[str] | None = None, full_verified: bool = False
) -> None:
    """Update cell inhabitation status from Lean 4 verification results."""
    errs = error_fitch_ids or set()
    if full_verified:
        for c in sheet.cells:
            if c.role in ("claim", "calc", "goal") and c.id not in errs and not c.scope_error:
                c.status = "proved"
    else:
        for c in sheet.cells:
            if c.id not in errs and not c.scope_error and c.role in ("claim", "calc") and c.rule != "?":
                if c.status == "undecided":
                    c.status = "proved"
            elif c.id in errs and c.status == "proved":
                c.status = "undecided"

"""Bidirectional Fitch notation <-> Lean 4 compiler, parser, LaTeX formatter, and AST normalizer.

Maps nested Fitch natural-deduction & algebraic proof boxes 1-to-1 with structured Lean 4
tactic scopes (`intro`, `have`, `calc`, `by_cases`, `by_contra`, `induction`, `rcases`),
preserving line-level source maps so Lean 4 kernel diagnostics and goal states attach
directly to visual Fitch lines.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from typing import Any, Literal

LineKind = Literal["premise", "assumption", "step", "calc", "goal"]
ScopeKind = Literal["root", "subproof", "case", "induction_zero", "induction_succ", "by_contra"]


@dataclass
class FitchLine:
    """One line inside a Fitch proof box."""

    id: str
    formula: str
    rule: str = "Tactic"
    label: str = ""
    refs: list[str] = field(default_factory=list)
    kind: LineKind = "step"
    tactic: str = ""
    latex: str = ""

    def resolved_latex(self) -> str:
        return self.latex if self.latex else lean_expr_to_latex(self.formula)

    def to_dict(self) -> dict[str, Any]:
        return {
            "node_type": "line",
            "id": self.id,
            "label": self.label,
            "formula": self.formula,
            "latex": self.resolved_latex(),
            "rule": self.rule,
            "refs": list(self.refs),
            "kind": self.kind,
            "tactic": self.tactic,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FitchLine:
        return cls(
            id=str(data.get("id") or "l0"),
            formula=str(data.get("formula") or ""),
            rule=str(data.get("rule") or "Tactic"),
            label=str(data.get("label") or ""),
            refs=[str(r) for r in (data.get("refs") or ())],
            kind=data.get("kind") or "step",
            tactic=str(data.get("tactic") or ""),
            latex=str(data.get("latex") or ""),
        )


@dataclass
class FitchScope:
    """One vertical Fitch box containing top-bar assumptions and body lines / nested scopes."""

    id: str
    kind: ScopeKind = "root"
    title: str = ""
    assumptions: list[FitchLine] = field(default_factory=list)
    items: list[FitchLine | FitchScope] = field(default_factory=list)
    split_expr: str = ""  # e.g., induction variable `n` or by_cases proposition `P`

    def to_dict(self) -> dict[str, Any]:
        return {
            "node_type": "scope",
            "id": self.id,
            "kind": self.kind,
            "title": self.title,
            "split_expr": self.split_expr,
            "assumptions": [a.to_dict() for a in self.assumptions],
            "items": [it.to_dict() for it in self.items],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FitchScope:
        assumptions = [FitchLine.from_dict(a) for a in (data.get("assumptions") or ())]
        items: list[FitchLine | FitchScope] = []
        for raw in data.get("items") or ():
            if raw.get("node_type") == "scope" or "items" in raw:
                items.append(cls.from_dict(raw))
            else:
                items.append(FitchLine.from_dict(raw))
        return cls(
            id=str(data.get("id") or "s0"),
            kind=data.get("kind") or "root",
            title=str(data.get("title") or ""),
            assumptions=assumptions,
            items=items,
            split_expr=str(data.get("split_expr") or ""),
        )


@dataclass(frozen=True)
class CompiledFitch:
    """Lean 4 tactic body plus bidirectional line map to visual Fitch line IDs."""

    tactic_body: str
    line_to_fitch_id: dict[int, str]  # 1-indexed line offset within tactic_body -> FitchLine.id


# Deterministic Lean expression -> LaTeX converter for SmartMath rendering
_LEAN_TO_TEX_REPLACEMENTS: tuple[tuple[str, str], ...] = (
    ("↔", r" \leftrightarrow "),
    ("<->", r" \leftrightarrow "),
    ("→", r" \to "),
    ("->", r" \to "),
    ("∀", r"\forall "),
    ("∃", r"\exists "),
    ("∧", r" \land "),
    ("/\\", r" \land "),
    ("∨", r" \lor "),
    ("\\/", r" \lor "),
    ("¬", r"\neg "),
    ("≤", r" \le "),
    ("<=", r" \le "),
    ("≥", r" \ge "),
    (">=", r" \ge "),
    ("≠", r" \ne "),
    ("!=", r" \ne "),
    ("∣", r" \mid "),
    ("ℕ", r"\mathbb{N}"),
    ("ℤ", r"\mathbb{Z}"),
    ("ℚ", r"\mathbb{Q}"),
    ("ℝ", r"\mathbb{R}"),
    ("False", r"\bot"),
    ("True", r"\top"),
    ("*", r" \cdot "),
)


def lean_expr_to_latex(expr: str) -> str:
    """Convert a Lean 4 / Fitch math expression cleanly into KaTeX-compatible LaTeX."""
    s = (expr or "").strip()
    if not s:
        return ""
    s = re.sub(r"\bNat\b", r"\\mathbb{N}", s)
    s = re.sub(r"\bInt\b", r"\\mathbb{Z}", s)
    s = re.sub(r"\bRat\b", r"\\mathbb{Q}", s)
    s = re.sub(r"\bReal\b", r"\\mathbb{R}", s)
    for src, dst in _LEAN_TO_TEX_REPLACEMENTS:
        s = s.replace(src, dst)
    # Compact exponent notation like a^2 -> a^{2}
    s = re.sub(r"\^([A-Za-z0-9]+)", r"^{\1}", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def _rule_to_lean_tactic(line: FitchLine) -> str:
    """Map a Fitch justification rule + refs + optional tactic override into valid Lean 4."""
    if line.tactic.strip():
        return line.tactic.strip()

    raw_rule = (line.rule or "").strip()
    rule = raw_rule.lower()
    refs = [r.strip() for r in line.refs if r.strip()]

    if rule in ("", "?", "hole", "open", "sorry"):
        return "sorry"
    if rule in (
        "omega",
        "grind",
        "linarith",
        "ring",
        "simp",
        "decide",
        "rfl",
        "trivial",
        "assumption",
        "exact?",
        "apply?",
        "simp?",
    ):
        return rule
    if (
        raw_rule.startswith(("exact ", "apply ", "rw ", "simp ", "refine ", "intro ", "rcases ", "cases ", "first "))
        or ";" in raw_rule
    ):
        return raw_rule
    if rule.startswith(("exists ", "use ")):
        witness_expr = raw_rule.split(None, 1)[1].strip()
        return f"exact ⟨{witness_expr}, by first | rfl | omega | grind | decide⟩"
    if rule in ("reit", "reiterate", "exact"):
        return f"exact {refs[0]}" if refs else "assumption"
    if rule in ("→e", "->e", "mp", "modus ponens"):
        if len(refs) >= 2:
            return f"exact {refs[0]} {refs[1]}"
        return f"exact {refs[0]}" if refs else "assumption"
    if rule in ("∧i", "/\\i", "and_intro"):
        if len(refs) >= 2:
            return f"exact ⟨{refs[0]}, {refs[1]}⟩"
        return "constructor"
    if rule in ("∧e1", "∧el", "and_left"):
        return f"exact {refs[0]}.1" if refs else "assumption"
    if rule in ("∧e2", "∧er", "and_right"):
        return f"exact {refs[0]}.2" if refs else "assumption"
    if rule in ("∨i1", "∨il", "or_left"):
        return f"exact Or.inl {refs[0]}" if refs else "left"
    if rule in ("∨i2", "∨ir", "or_right"):
        return f"exact Or.inr {refs[0]}" if refs else "right"
    if rule in ("¬e", "~e", "neg_elim"):
        if len(refs) >= 2:
            return f"exact {refs[0]} {refs[1]}"
        return "contradiction"
    if rule in ("⊥e", "ex_falso", "contradiction"):
        return f"exact False.elim {refs[0]}" if refs else "contradiction"
    if rule in ("rw", "rewrite"):
        if refs:
            return f"rw [{', '.join(refs)}]"
        return "rfl"
    if rule in ("apply",):
        return f"apply {refs[0]}" if refs else "assumption"
    if rule in ("exists", "∃i", "use"):
        if len(refs) >= 2:
            return f"exact ⟨{refs[0]}, {refs[1]}⟩"
        if len(refs) == 1:
            return f"exact ⟨{refs[0]}, by first | rfl | omega | grind | decide⟩"
        return "assumption"
    if refs:
        return f"exact {' '.join(refs)}"
    if rule == "have":
        return "sorry"
    return "first | omega | grind"


def _emit_scope(
    scope: FitchScope,
    indent: int,
    out_lines: list[str],
    line_map: dict[int, str],
) -> None:
    pad = " " * indent

    # Emit scope entry tactics for assumptions (skip root premises already in theorem signature)
    if scope.kind == "subproof":
        intro_names = [a.label.strip() or f"h_{i}" for i, a in enumerate(scope.assumptions)]
        if intro_names:
            out_lines.append(f"{pad}intro {' '.join(intro_names)}")
            line_map[len(out_lines)] = scope.assumptions[0].id
    elif scope.kind == "by_contra":
        cname = scope.assumptions[0].label.strip() if scope.assumptions else "hcontra"
        out_lines.append(f"{pad}by_contra {cname or 'hcontra'}")
        line_map[len(out_lines)] = scope.assumptions[0].id if scope.assumptions else scope.id

    # Emit items inside this scope, grouping consecutive `calc` lines into a single `calc` block
    i = 0
    items = scope.items
    while i < len(items):
        node = items[i]
        if isinstance(node, FitchScope):
            if node.kind == "induction_zero":
                var = (node.split_expr or "n").strip()
                succ_node: FitchScope | None = None
                if (
                    i + 1 < len(items)
                    and isinstance(items[i + 1], FitchScope)
                    and items[i + 1].kind == "induction_succ"
                ):
                    succ_node = items[i + 1]
                    i += 1
                out_lines.append(f"{pad}induction {var} with")
                line_map[len(out_lines)] = node.id
                out_lines.append(f"{pad}| zero =>")
                _emit_scope(node, indent + 2, out_lines, line_map)
                if succ_node is not None:
                    binders = [a.label.strip() for a in succ_node.assumptions if a.label.strip()]
                    k_name = binders[0] if len(binders) >= 1 else "k"
                    ih_name = binders[1] if len(binders) >= 2 else "ih"
                    out_lines.append(f"{pad}| succ {k_name} {ih_name} =>")
                    _emit_scope(succ_node, indent + 2, out_lines, line_map)
                i += 1
                continue

            if node.kind == "case" and node.split_expr.startswith("rcases:"):
                or_hyp = node.split_expr.split(":", 1)[1].strip() or "h"
                left_var = node.assumptions[0].label.strip() if node.assumptions else "hl"
                right_node: FitchScope | None = None
                if i + 1 < len(items) and isinstance(items[i + 1], FitchScope) and items[i + 1].kind == "case":
                    right_node = items[i + 1]
                    i += 1
                right_var = right_node.assumptions[0].label.strip() if (right_node and right_node.assumptions) else "hr"
                out_lines.append(f"{pad}rcases {or_hyp} with {left_var or 'hl'} | {right_var or 'hr'}")
                line_map[len(out_lines)] = node.assumptions[0].id if node.assumptions else node.id
                out_lines.append(f"{pad}·")
                for sub_it in node.items:
                    _emit_scope(FitchScope(id=node.id, kind="root", items=[sub_it]), indent + 2, out_lines, line_map)
                if right_node is not None:
                    out_lines.append(f"{pad}·")
                    for sub_it in right_node.items:
                        _emit_scope(
                            FitchScope(id=right_node.id, kind="root", items=[sub_it]),
                            indent + 2,
                            out_lines,
                            line_map,
                        )
                i += 1
                continue

            if node.kind == "case" and node.split_expr.strip():
                # Pair adjacent case scopes into `by_cases`
                case_var = node.assumptions[0].label.strip() if node.assumptions else "hc"
                out_lines.append(f"{pad}by_cases {case_var or 'hc'} : {node.split_expr.strip()}")
                line_map[len(out_lines)] = node.id
                out_lines.append(f"{pad}·")
                _emit_scope(node, indent + 2, out_lines, line_map)
                if i + 1 < len(items) and isinstance(items[i + 1], FitchScope) and items[i + 1].kind == "case":
                    i += 1
                    out_lines.append(f"{pad}·")
                    _emit_scope(items[i], indent + 2, out_lines, line_map)
                i += 1
                continue

            # Closed intermediate subordinate proof `[| h : A ... | hb : B]` followed by outer items:
            # emit `have sub_<id> : (A) → (B) := by` so outer lines can cite/apply `sub_<id>` ("eat itself")!
            if (
                node.kind == "subproof"
                and i < len(items) - 1
                and len(node.assumptions) >= 1
                and len(node.items) >= 1
                and isinstance(node.items[-1], FitchLine)
            ):
                last_ln = node.items[-1]
                ant_chain = " → ".join(f"({a.formula.strip()})" for a in node.assumptions)
                imp_type = f"{ant_chain} → ({last_ln.formula.strip()})"
                sub_name = f"sub_{node.id}"
                out_lines.append(f"{pad}have {sub_name} : {imp_type} := by")
                line_map[len(out_lines)] = node.assumptions[0].id
                _emit_scope(node, indent + 2, out_lines, line_map)
                if last_ln.kind != "goal" and last_ln.label.strip():
                    out_lines.append(f"{pad}  exact {last_ln.label.strip()}")
                    line_map[len(out_lines)] = last_ln.id
                i += 1
                continue

            # Open-to-end nested subproof or by_contra
            _emit_scope(node, indent, out_lines, line_map)
            i += 1
            continue

        # FitchLine
        if node.kind == "premise":
            i += 1
            continue

        if node.kind == "calc":
            out_lines.append(f"{pad}calc")
            first = True
            while i < len(items) and isinstance(items[i], FitchLine) and items[i].kind == "calc":
                cline = items[i]
                assert isinstance(cline, FitchLine)
                tac = _rule_to_lean_tactic(cline)
                expr = cline.formula.strip()
                if first:
                    out_lines.append(f"{pad}  {expr} := by {tac}")
                    first = False
                else:
                    if not expr.startswith(("_ ", "=", "≤", "<", "≥", ">")):
                        expr = f"_ = {expr}"
                    elif not expr.startswith("_ "):
                        expr = f"_ {expr}"
                    out_lines.append(f"{pad}  {expr} := by {tac}")
                line_map[len(out_lines)] = cline.id
                i += 1
            continue

        tac = _rule_to_lean_tactic(node)
        is_last = (i == len(items) - 1) and node.kind == "goal"
        if node.rule.strip().lower() in ("∃e", "existselim") or tac.startswith("rcases "):
            out_lines.append(f"{pad}{tac}")
            line_map[len(out_lines)] = node.id
        elif node.kind == "goal" or (is_last and not node.label.strip()):
            # Final closing tactic for this scope
            out_lines.append(f"{pad}{tac}")
            line_map[len(out_lines)] = node.id
        elif node.formula.strip() and node.label.strip():
            out_lines.append(f"{pad}have {node.label.strip()} : {node.formula.strip()} := by {tac}")
            line_map[len(out_lines)] = node.id
        elif node.formula.strip() and node.rule.strip().lower() == "have":
            out_lines.append(f"{pad}have : {node.formula.strip()} := by {tac}")
            line_map[len(out_lines)] = node.id
        else:
            out_lines.append(f"{pad}{tac}")
            line_map[len(out_lines)] = node.id
        i += 1


def fitch_to_lean(root: FitchScope) -> CompiledFitch:
    """Compile a Fitch proof tree into an indented Lean 4 tactic body with line mapping."""
    out_lines: list[str] = []
    line_map: dict[int, str] = {}
    _emit_scope(root, indent=2, out_lines=out_lines, line_map=line_map)
    if not out_lines:
        out_lines.append("  sorry")
    return CompiledFitch(tactic_body="\n".join(out_lines), line_to_fitch_id=line_map)


# --- Reverse parser: Lean 4 tactic script -> structured FitchScope tree ---

_HAVE_RE = re.compile(r"^have\s+([A-Za-z0-9_']*)\s*:\s*(.+?)\s*:=\s*(?:by\s+)?(.+)$")
_HAVE_HEAD_BY_RE = re.compile(r"^have\s+([A-Za-z0-9_']*)\s*:\s*(.+?)\s*:=\s*by$")
_INTRO_RE = re.compile(r"^intro\s+(.+)$")
_BY_CASES_RE = re.compile(r"^by_cases\s+([A-Za-z0-9_']+)\s*:\s*(.+)$")
_BY_CONTRA_RE = re.compile(r"^by_contra(?:\s+([A-Za-z0-9_']+))?$")
_INDUCTION_RE = re.compile(r"^induction\s+([A-Za-z0-9_']+)\s+with$")
_CASE_BRANCH_RE = re.compile(r"^\|\s*([A-Za-z0-9_']+)\s*(.*?)\s*=>\s*(.*)$")


def iter_lean_binders(binders_str: str, *, include_implicit: bool = True) -> list[tuple[str, str]]:
    """Scan balanced `(names : Type)` and optional `{names : Type}` binders (supporting nested parens in `Type`)."""
    out: list[tuple[str, str]] = []
    allowed_open = "({" if include_implicit else "("
    n = len(binders_str)
    i = 0
    while i < n:
        ch = binders_str[i]
        if ch not in allowed_open:
            i += 1
            continue
        close_ch = ")" if ch == "(" else "}"
        depth = 0
        j = i
        colon_pos = -1
        while j < n:
            c = binders_str[j]
            if c in "([{⟨":
                depth += 1
            elif c in ")]}⟩":
                depth -= 1
                if depth == 0 and c == close_ch:
                    break
            elif c == ":" and depth == 1 and colon_pos < 0:
                colon_pos = j
            j += 1
        if colon_pos > i + 1 and j < n:
            names = binders_str[i + 1 : colon_pos].strip()
            typ = binders_str[colon_pos + 1 : j].strip()
            if names and typ:
                out.append((names, typ))
        i = j + 1
    return out


def _extract_premises_from_signature(signature: str) -> tuple[list[FitchLine], str]:
    """Parse `(h1 : P) (x : Nat) : Goal` into premise FitchLines and goal string."""
    premises: list[FitchLine] = []
    s = (signature or "").strip()
    # Find top-level `:` separating binders from goal type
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

    for idx, (names, typ) in enumerate(iter_lean_binders(binders_str, include_implicit=False)):
        premises.append(
            FitchLine(
                id=f"p{idx}",
                label=names,
                formula=f"{names} : {typ}",
                rule="Premise",
                kind="premise",
            )
        )
    return premises, goal_str


def _strip_outer_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        ok = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    ok = False
                    break
        if ok:
            s = s[1:-1].strip()
        else:
            break
    return s


def _peel_intro_hypothesis(goal_str: str, fallback_name: str) -> tuple[str, str]:
    """Peel one `intro` binder off `A → B`, `¬A` (`A → False`), or `∀ x, Body`."""
    g = _strip_outer_parens(goal_str)
    if not g:
        return fallback_name, ""
    # Top-level `→` or `->`
    depth = 0
    for idx, ch in enumerate(g):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                return _strip_outer_parens(g[:idx]), _strip_outer_parens(g[idx + 1 :])
            if g.startswith("->", idx):
                return _strip_outer_parens(g[:idx]), _strip_outer_parens(g[idx + 2 :])
    # Definitional `¬A` === `A → False`
    if g.startswith("¬"):
        inner = _strip_outer_parens(g[1:])
        return inner, "False"
    if g.startswith("∀") and "," in g:
        head_part, rest = g[1:].split(",", 1)
        head_s = head_part.strip()
        if ":" in head_s:
            vars_s, typ_s = head_s.split(":", 1)
            vlist = [v for v in vars_s.split() if v]
            if len(vlist) > 1:
                rem_vars = " ".join(vlist[1:])
                return f"{fallback_name} : {typ_s.strip()}", f"∀ {rem_vars} : {typ_s.strip()}, {rest.strip()}"
            return f"{fallback_name} : {typ_s.strip()}", rest.strip()
        return fallback_name, rest.strip()
    return fallback_name, g


def lean_to_fitch(tactic_body: str, *, theorem_signature: str = "") -> FitchScope:
    """Parse any Lean 4 tactic proof back into a visual nested FitchScope tree."""
    premises, goal_str = _extract_premises_from_signature(theorem_signature)
    active_goal = goal_str
    root = FitchScope(
        id="s_root",
        kind="root",
        title=f"Goal: {goal_str}" if goal_str else "Proof",
        assumptions=premises,
        items=[],
    )

    raw_lines_unfolded = [
        ln for ln in (tactic_body or "").splitlines() if ln.strip() and not ln.strip().startswith("--")
    ]
    raw_lines: list[str] = []
    idx_ln = 0
    while idx_ln < len(raw_lines_unfolded):
        cur = raw_lines_unfolded[idx_ln]
        cur_indent = len(cur) - len(cur.lstrip(" "))
        if _HAVE_HEAD_BY_RE.match(cur.strip()):
            sub_tacs: list[str] = []
            idx_ln += 1
            while idx_ln < len(raw_lines_unfolded):
                nxt = raw_lines_unfolded[idx_ln]
                nxt_indent = len(nxt) - len(nxt.lstrip(" "))
                if nxt_indent <= cur_indent:
                    break
                sub_tacs.append(nxt.strip())
                idx_ln += 1
            joined_tac = "; ".join(sub_tacs) if sub_tacs else "sorry"
            raw_lines.append(f"{cur.rstrip()} {joined_tac}")
            continue
        raw_lines.append(cur)
        idx_ln += 1
    counter = 0

    def next_id(prefix: str) -> str:
        nonlocal counter
        counter += 1
        return f"{prefix}{counter}"

    current_scope = root
    scope_stack: list[tuple[int, FitchScope]] = [(-1, root)]
    in_calc = False
    pending_induction_var = ""

    for raw in raw_lines:
        indent = len(raw) - len(raw.lstrip(" "))
        line = raw.strip()

        # Pop scopes if dedented (for case/branch blocks)
        while len(scope_stack) > 1 and indent <= scope_stack[-1][0] and not line.startswith("|"):
            scope_stack.pop()
            current_scope = scope_stack[-1][1]

        if line == "calc":
            in_calc = True
            continue

        if in_calc and (":=" in line or line.startswith(("_", "=", "≤", "<", "≥", ">"))):
            parts = line.split(":=", 1)
            lhs = parts[0].strip()
            if lhs.startswith("_ "):
                lhs = lhs[2:].strip()
            rhs = parts[1].strip() if len(parts) > 1 else "rfl"
            rhs = re.sub(r"^by\s+", "", rhs).strip()
            current_scope.items.append(
                FitchLine(
                    id=next_id("c"),
                    formula=lhs,
                    rule="Calc",
                    tactic=rhs,
                    kind="calc",
                )
            )
            continue
        else:
            in_calc = False

        if line.startswith("·"):
            sub_body = line[1:].strip()
            branch = FitchScope(id=next_id("s"), kind="case", title="Branch", assumptions=[], items=[])
            current_scope.items.append(branch)
            scope_stack.append((indent, branch))
            current_scope = branch
            if sub_body:
                current_scope.items.append(
                    FitchLine(id=next_id("l"), formula=sub_body, rule="Tactic", tactic=sub_body, kind="step")
                )
            continue

        m_ind = _INDUCTION_RE.match(line)
        if m_ind:
            pending_induction_var = m_ind.group(1)
            continue

        m_br = _CASE_BRANCH_RE.match(line)
        if m_br:
            ctor, binders, inline_tac = m_br.group(1), m_br.group(2).strip(), m_br.group(3).strip()
            # Attach induction/cases branches to enclosing scope
            while len(scope_stack) > 1 and scope_stack[-1][1].kind in ("induction_zero", "induction_succ", "case"):
                scope_stack.pop()
            parent = scope_stack[-1][1]
            skind: ScopeKind = "induction_zero" if ctor == "zero" else ("induction_succ" if ctor == "succ" else "case")
            assumps = [
                FitchLine(id=next_id("a"), label=b, formula=b, rule="Assume", kind="assumption")
                for b in binders.split()
                if b
            ]
            br_scope = FitchScope(
                id=next_id("s"),
                kind=skind,
                title=f"Case {ctor}" + (f" ({binders})" if binders else ""),
                split_expr=pending_induction_var if skind == "induction_zero" else "",
                assumptions=assumps,
                items=[],
            )
            parent.items.append(br_scope)
            scope_stack.append((indent, br_scope))
            current_scope = br_scope
            if inline_tac:
                current_scope.items.append(
                    FitchLine(id=next_id("l"), formula=inline_tac, rule="Tactic", tactic=inline_tac, kind="goal")
                )
            continue

        m_intro = _INTRO_RE.match(line)
        if m_intro:
            names = [n for n in m_intro.group(1).strip().split() if n]
            assumps: list[FitchLine] = []
            for n in names:
                hyp_prop, active_goal = _peel_intro_hypothesis(active_goal, n)
                assumps.append(FitchLine(id=next_id("a"), label=n, formula=hyp_prop, rule="Assume", kind="assumption"))
            sub = FitchScope(
                id=next_id("s"),
                kind="subproof",
                title=f"Assume {', '.join(names)}",
                assumptions=assumps,
                items=[],
            )
            current_scope.items.append(sub)
            scope_stack.append((indent - 1, sub))
            current_scope = sub
            continue

        m_bc = _BY_CASES_RE.match(line)
        if m_bc:
            cname, prop = m_bc.group(1), m_bc.group(2).strip()
            current_scope.items.append(
                FitchLine(
                    id=next_id("l"),
                    label=cname,
                    formula=f"{prop} ∨ ¬({prop})",
                    rule="ByCases",
                    tactic=line,
                    kind="step",
                )
            )
            continue

        m_contra = _BY_CONTRA_RE.match(line)
        if m_contra:
            cname = m_contra.group(1) or "hcontra"
            sub = FitchScope(
                id=next_id("s"),
                kind="by_contra",
                title=f"Assume ¬Goal ({cname})",
                assumptions=[
                    FitchLine(
                        id=next_id("a"), label=cname, formula=f"{cname} : ¬Goal", rule="Assume", kind="assumption"
                    )
                ],
                items=[],
            )
            current_scope.items.append(sub)
            scope_stack.append((indent - 1, sub))
            current_scope = sub
            continue

        m_have = _HAVE_RE.match(line)
        if m_have:
            lbl, prop, tac = m_have.group(1).strip(), m_have.group(2).strip(), m_have.group(3).strip()
            current_scope.items.append(
                FitchLine(
                    id=next_id("l"),
                    label=lbl,
                    formula=prop,
                    rule="Have",
                    tactic=tac,
                    kind="step",
                )
            )
            continue

        # General tactic step
        rule_name = line.split()[0].capitalize() if line.split() else "Tactic"
        current_scope.items.append(
            FitchLine(
                id=next_id("l"),
                formula=(active_goal or goal_str)
                if line.startswith(("exact ", "omega", "grind", "rfl", "decide", "simp", "linarith", "ring"))
                else line,
                rule=rule_name,
                tactic=line,
                kind="goal" if line == raw_lines[-1].strip() else "step",
            )
        )

    return root


# --- Canonical proof AST normalization & metrics (Codewars-style grouping + proof golf) ---

_COMMENT_LINE_RE = re.compile(r"--[^\n]*")
_BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)
_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[^\sA-Za-z0-9_']+")
_LEAN_KEYWORDS = frozenset(
    {
        "by",
        "intro",
        "intros",
        "have",
        "show",
        "exact",
        "apply",
        "rw",
        "simp",
        "simp_all",
        "omega",
        "decide",
        "rfl",
        "ring",
        "linarith",
        "nlinarith",
        "calc",
        "induction",
        "with",
        "zero",
        "succ",
        "cases",
        "rcases",
        "by_cases",
        "by_contra",
        "constructor",
        "left",
        "right",
        "refine",
        "use",
        "obtain",
        "contradiction",
        "trivial",
        "assumption",
        "fun",
        "match",
        "if",
        "then",
        "else",
        "let",
        "in",
        "Nat",
        "Int",
        "Rat",
        "Real",
        "Prop",
        "True",
        "False",
        "Or",
        "And",
        "Not",
        "Eq",
        "Classical",
        "MathWars",
    }
)
_SLEDGEHAMMERS = frozenset({"omega", "decide", "simp", "simp_all", "aesop", "grind", "tauto"})


def canonicalize_proof(tactic_body: str) -> tuple[str, str]:
    """Return `(normalized_skeleton, sha256_hex)` collapsing whitespace, comments, and local binder renames."""
    cleaned = _BLOCK_COMMENT_RE.sub("", tactic_body or "")
    cleaned = _COMMENT_LINE_RE.sub("", cleaned)
    tokens = _TOKEN_RE.findall(cleaned)

    # Alpha-normalize local identifiers introduced via `intro`/`have`/`by_contra`/`by_cases`
    rename: dict[str, str] = {}
    out: list[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in ("intro", "by_contra", "by_cases") and i + 1 < len(tokens):
            out.append(tok)
            i += 1
            while (
                i < len(tokens)
                and re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", tokens[i])
                and tokens[i] not in _LEAN_KEYWORDS
            ):
                name = tokens[i]
                if name not in rename:
                    rename[name] = f"v{len(rename)}"
                out.append(rename[name])
                i += 1
            continue
        if tok == "have" and i + 1 < len(tokens) and tokens[i + 1] != ":":
            out.append(tok)
            name = tokens[i + 1]
            if name not in _LEAN_KEYWORDS:
                if name not in rename:
                    rename[name] = f"v{len(rename)}"
                out.append(rename[name])
            else:
                out.append(name)
            i += 2
            continue
        out.append(rename.get(tok, tok))
        i += 1

    skeleton = " ".join(out)
    digest = hashlib.sha256(skeleton.encode("utf-8")).hexdigest()[:16]
    return skeleton, digest


def _scope_depth(scope: FitchScope) -> int:
    sub_depths = [_scope_depth(it) for it in scope.items if isinstance(it, FitchScope)]
    return 1 + (max(sub_depths) if sub_depths else 0)


def compute_proof_metrics(
    tactic_body: str,
    fitch_tree: FitchScope,
    axioms: list[str],
) -> dict[str, Any]:
    """Compute transparent formal proof metrics displayed alongside community ratings."""
    cleaned = _BLOCK_COMMENT_RE.sub("", tactic_body or "")
    cleaned = _COMMENT_LINE_RE.sub("", cleaned)
    non_empty = [ln.strip() for ln in cleaned.splitlines() if ln.strip()]
    tokens = _TOKEN_RE.findall(cleaned)
    sledge_hits = sum(1 for t in tokens if t in _SLEDGEHAMMERS)
    tactic_lines = max(1, len(non_empty))
    uses_classical = any("Classical.choice" in ax for ax in axioms)
    return {
        "step_count": len(non_empty),
        "token_count": len(tokens),
        "fitch_depth": _scope_depth(fitch_tree),
        "sledgehammer_ratio": round(min(1.0, sledge_hits / tactic_lines), 3),
        "constructive": not uses_classical,
        "axioms": list(axioms),
    }

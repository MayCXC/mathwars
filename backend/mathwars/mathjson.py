"""Normative MathJSON (https://cortexjs.io/math-json/) AST & lean-beam ProofState bridge.

Implements a single server-side recursive-descent mathematical parser (#day43 style)
producing standard MathJSON S-expressions (`["LessEqual", ["Multiply", 2, "a", "x"], ...]`),
alongside:
- SymPy -> MathJSON conversion (`sympy_to_mathjson`)
- MathJSON -> LaTeX / Lean 4 / canonical Fitch formula projections
- Exact arbitrary-precision `fractions.Fraction` + Boolean evaluator for domain witness checking
- `lean-beam` (`Beam/LSP/Lib/Goal.lean`) `ProofState` / `Goal` / `GoalHyp` JSON projection
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import sympy as sp

# IEEE-754 safe integer threshold per MathJSON spec; larger integers use `{"num": "..."}`
_MAX_SAFE_INT = 9_007_199_254_740_991

MathJson = int | float | str | list[Any] | dict[str, Any]


def make_int_node(val: int) -> MathJson:
    if abs(val) > _MAX_SAFE_INT:
        return {"num": str(val)}
    return int(val)


def unwrap_mathjson(node: MathJson) -> tuple[MathJson, dict[str, Any]]:
    """Unwrap MathJSON object metadata (`{"fn": [...]}`, `{"sym": "..."}`, `{"num": "..."}`)."""
    if isinstance(node, dict):
        meta = {k: v for k, v in node.items() if k not in ("fn", "sym", "num", "str")}
        if "fn" in node and isinstance(node["fn"], list):
            return node["fn"], meta
        if "sym" in node:
            return str(node["sym"]), meta
        if "num" in node:
            raw = str(node["num"])
            if "." in raw or "e" in raw.lower():
                return float(raw), meta
            return int(raw), meta
    return node, {}


# --- Tokenizer ---


@dataclass(frozen=True)
class _Tok:
    kind: str  # "NUM" | "SYM" | "OP" | "LP" | "RP" | "LA" | "RA" | "COMMA" | "COLON" | "EOF"
    val: str
    lo: int
    hi: int


_TYPE_SYMBOLS: dict[str, str] = {
    "Nat": "NaturalNumbers",
    "ℕ": "NaturalNumbers",
    "Int": "Integers",
    "ℤ": "Integers",
    "Rat": "Rationals",
    "ℚ": "Rationals",
    "Real": "RealNumbers",
    "ℝ": "RealNumbers",
    "Prop": "Booleans",
    "True": "True",
    "⊤": "True",
    "False": "False",
    "⊥": "False",
}

_MULTI_OPS: tuple[tuple[str, str], ...] = (
    ("<->", "↔"),
    ("->", "→"),
    ("/\\", "∧"),
    ("\\/", "∨"),
    ("<=", "≤"),
    (">=", "≥"),
    ("!=", "≠"),
    ("==", "="),
    (":=", ":="),
)

_SINGLE_OPS = frozenset("+-*/^=<>↔→∧∨¬≤≥≠∣∈:")

_LATEX_CMD_TOKENS: dict[str, tuple[str, str]] = {
    "leftrightarrow": ("OP", "↔"),
    "iff": ("OP", "↔"),
    "rightarrow": ("OP", "→"),
    "implies": ("OP", "→"),
    "to": ("OP", "→"),
    "forall": ("QUANT", "∀"),
    "exists": ("QUANT", "∃"),
    "land": ("OP", "∧"),
    "wedge": ("OP", "∧"),
    "lor": ("OP", "∨"),
    "vee": ("OP", "∨"),
    "neg": ("OP", "¬"),
    "lnot": ("OP", "¬"),
    "leq": ("OP", "≤"),
    "le": ("OP", "≤"),
    "geq": ("OP", "≥"),
    "ge": ("OP", "≥"),
    "neq": ("OP", "≠"),
    "ne": ("OP", "≠"),
    "mid": ("OP", "∣"),
    "cdot": ("OP", "*"),
    "times": ("OP", "*"),
    "in": ("OP", "∈"),
    "bot": ("SYM", "False"),
    "top": ("SYM", "True"),
    "pi": ("SYM", "Pi"),
}
_LATEX_IGNORED_CMDS = frozenset({"left", "right", "quad", "qquad", "displaystyle", "textstyle"})
_LATEX_STRUCTURAL_CMDS = frozenset({"frac", "sqrt", "text", "mathrm", "operatorname", "mathbb"})


def _tokenize(src: str) -> list[_Tok]:
    s = src.strip().replace("−", "-").replace("×", "*").replace("·", "*").replace("÷", "/")
    out: list[_Tok] = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch.isspace():
            i += 1
            continue
        matched_multi = False
        for pat, rep in _MULTI_OPS:
            if s.startswith(pat, i):
                kind = "COLON" if rep == ":" else "OP"
                out.append(_Tok(kind, rep, i, i + len(pat)))
                i += len(pat)
                matched_multi = True
                break
        if matched_multi:
            continue
        # Direct character-stream LaTeX command lexing (`\frac`, `\sqrt`, `\mathbb`, `\to`, ...)
        if ch == "\\":
            if i + 1 < n and not s[i + 1].isalpha():
                # Spacing escapes `\,`, `\;`, `\!`, `\ ` or escaped braces `\{`, `\}`
                i += 2
                continue
            start = i
            i += 1
            while i < n and s[i].isalpha():
                i += 1
            cmd = s[start + 1 : i]
            if cmd in _LATEX_IGNORED_CMDS:
                continue
            if cmd in _LATEX_CMD_TOKENS:
                tkind, tval = _LATEX_CMD_TOKENS[cmd]
                out.append(_Tok(tkind, tval, start, i))
                continue
            if cmd in _LATEX_STRUCTURAL_CMDS:
                out.append(_Tok("CMD", cmd, start, i))
                continue
            if cmd in _FUNC_HEAD_MAP or cmd in _KNOWN_FUNCTIONS:
                out.append(_Tok("SYM", cmd, start, i))
                continue
            out.append(_Tok("SYM", cmd or "\\", start, i))
            continue
        if ch in "([{":
            out.append(_Tok("LP", ch, i, i + 1))
            i += 1
            continue
        if ch in ")]}":
            out.append(_Tok("RP", ch, i, i + 1))
            i += 1
            continue
        if ch == "⟨":
            out.append(_Tok("LA", ch, i, i + 1))
            i += 1
            continue
        if ch == "⟩":
            out.append(_Tok("RA", ch, i, i + 1))
            i += 1
            continue
        if ch == ",":
            out.append(_Tok("COMMA", ch, i, i + 1))
            i += 1
            continue
        if ch == ":":
            out.append(_Tok("COLON", ":", i, i + 1))
            i += 1
            continue
        if ch in ("∀", "∃"):
            out.append(_Tok("QUANT", ch, i, i + 1))
            i += 1
            continue
        if ch == "|":
            out.append(_Tok("OP", "∣", i, i + 1))
            i += 1
            continue
        if ch in _SINGLE_OPS:
            out.append(_Tok("OP", ch, i, i + 1))
            i += 1
            continue
        if ch.isdigit():
            start = i
            while i < n and (s[i].isdigit() or (s[i] == "." and i + 1 < n and s[i + 1].isdigit())):
                i += 1
            out.append(_Tok("NUM", s[start:i], start, i))
            continue
        if ch.isalpha() or ch in ("_", "ℕ", "ℤ", "ℚ", "ℝ", "⊤", "⊥", "?"):
            start = i
            i += 1
            while i < n and (s[i].isalnum() or s[i] in ("_", "'", ".")):
                i += 1
            word = s[start:i]
            if word in ("forall",):
                out.append(_Tok("QUANT", "∀", start, i))
            elif word in ("exists",):
                out.append(_Tok("QUANT", "∃", start, i))
            elif word in ("not",):
                out.append(_Tok("OP", "¬", start, i))
            elif word in ("and",):
                out.append(_Tok("OP", "∧", start, i))
            elif word in ("or",):
                out.append(_Tok("OP", "∨", start, i))
            elif word in ("in",):
                out.append(_Tok("OP", "∈", start, i))
            else:
                out.append(_Tok("SYM", word, start, i))
            continue
        # Fallback single character symbol
        out.append(_Tok("SYM", ch, i, i + 1))
        i += 1
    out.append(_Tok("EOF", "", n, n))
    return out


# --- Recursive-Descent Parser (#day43) -> MathJSON ---

_KNOWN_FUNCTIONS = frozenset(
    {
        "sqrt",
        "sin",
        "cos",
        "tan",
        "exp",
        "log",
        "ln",
        "abs",
        "Abs",
        "floor",
        "ceiling",
        "MathWars.sumTo",
        "MathWars.sumOdds",
        "MathWars.eulerPoly",
        "sumTo",
        "sumOdds",
        "eulerPoly",
    }
)

_FUNC_HEAD_MAP: dict[str, str] = {
    "sqrt": "Sqrt",
    "sin": "Sin",
    "cos": "Cos",
    "tan": "Tan",
    "exp": "Exp",
    "log": "Log",
    "ln": "Ln",
    "abs": "Abs",
    "Abs": "Abs",
    "floor": "Floor",
    "ceiling": "Ceil",
}


class _MathJsonParser:
    def __init__(self, tokens: list[_Tok], *, include_spans: bool = False) -> None:
        self.toks = tokens
        self.pos = 0
        self.include_spans = include_spans

    def peek(self, offset: int = 0) -> _Tok:
        idx = min(len(self.toks) - 1, self.pos + offset)
        return self.toks[idx]

    def consume(self) -> _Tok:
        t = self.toks[self.pos]
        if self.pos < len(self.toks) - 1:
            self.pos += 1
        return t

    def _wrap(self, expr: MathJson, lo: int, hi: int) -> MathJson:
        if not self.include_spans:
            return expr
        if isinstance(expr, list):
            return {"fn": expr, "sourceOffsets": [lo, hi]}
        return expr

    def parse(self) -> MathJson:
        if self.peek().kind == "EOF":
            return "Nothing"
        # Leading `:` in categorical Lean signature `: ¬(∀ ...)`
        if self.peek().kind == "COLON":
            self.consume()
        node = self.parse_binder_sequence_or_expr()
        return node

    def parse_binder_sequence_or_expr(self) -> MathJson:
        # Handle Lean theorem signatures like `(a b : Int) (h : P → Q) : Goal`
        binders: list[MathJson] = []
        saved = self.pos
        while self.peek().kind == "LP":
            b = self._try_parse_paren_binder()
            if b is None:
                break
            binders.extend(b)
        if binders and self.peek().kind == "COLON":
            self.consume()
            body = self.parse_iff()
            return ["ForAll", ["Tuple", *binders], body]
        self.pos = saved
        return self.parse_iff()

    def _try_parse_paren_binder(self) -> list[MathJson] | None:
        save = self.pos
        lp = self.consume()
        if lp.kind != "LP":
            self.pos = save
            return None
        names: list[str] = []
        while self.peek().kind == "SYM":
            names.append(self.consume().val)
        if not names or self.peek().kind != "COLON":
            self.pos = save
            return None
        self.consume()  # ':'
        typ = self.parse_iff()
        if self.peek().kind != "RP":
            self.pos = save
            return None
        self.consume()
        return [["Element", n, typ] for n in names]

    def parse_iff(self) -> MathJson:
        lo = self.peek().lo
        if self.peek().kind == "QUANT":
            return self.parse_quantifier()
        lhs = self.parse_implies()
        while self.peek().kind == "OP" and self.peek().val == "↔":
            self.consume()
            rhs = self.parse_implies()
            lhs = self._wrap(["Equivalent", lhs, rhs], lo, self.peek().lo)
        return lhs

    def parse_quantifier(self) -> MathJson:
        qtok = self.consume()
        head = "ForAll" if qtok.val == "∀" else "Exists"
        binders: list[MathJson] = []
        while self.peek().kind in ("SYM", "LP"):
            if self.peek().kind == "LP":
                parsed_b = self._try_parse_paren_binder()
                if parsed_b is not None:
                    binders.extend(parsed_b)
                    continue
                break
            names: list[str] = []
            while self.peek().kind == "SYM":
                names.append(self.consume().val)
            if self.peek().kind == "COLON":
                self.consume()
                dom = self.parse_add()
                binders.extend(["Element", n, dom] for n in names)
            else:
                binders.extend(names)
            if self.peek().kind == "COMMA":
                break
        if self.peek().kind in ("COMMA", "OP") and self.peek().val in (",", "."):
            self.consume()
        body = self.parse_iff()
        b_node: MathJson = binders[0] if len(binders) == 1 else ["Tuple", *binders]
        return self._wrap([head, b_node, body], qtok.lo, self.peek().lo)

    def parse_implies(self) -> MathJson:
        lo = self.peek().lo
        lhs = self.parse_or()
        if self.peek().kind == "OP" and self.peek().val == "→":
            self.consume()
            rhs = self.parse_implies()  # right-associative
            return self._wrap(["Implies", lhs, rhs], lo, self.peek().lo)
        return lhs

    def parse_or(self) -> MathJson:
        lo = self.peek().lo
        items = [self.parse_and()]
        while self.peek().kind == "OP" and self.peek().val == "∨":
            self.consume()
            items.append(self.parse_and())
        if len(items) == 1:
            return items[0]
        return self._wrap(["Or", *items], lo, self.peek().lo)

    def parse_and(self) -> MathJson:
        lo = self.peek().lo
        items = [self.parse_not()]
        while self.peek().kind == "OP" and self.peek().val == "∧":
            self.consume()
            items.append(self.parse_not())
        if len(items) == 1:
            return items[0]
        return self._wrap(["And", *items], lo, self.peek().lo)

    def parse_not(self) -> MathJson:
        if self.peek().kind == "OP" and self.peek().val == "¬":
            tok = self.consume()
            inner = self.parse_not()
            return self._wrap(["Not", inner], tok.lo, self.peek().lo)
        return self.parse_relation()

    def parse_relation(self) -> MathJson:
        lo = self.peek().lo
        lhs = self.parse_add()
        rel_map = {
            "=": "Equal",
            ":=": "Assign",
            "≠": "NotEqual",
            "<": "Less",
            "≤": "LessEqual",
            ">": "Greater",
            "≥": "GreaterEqual",
            "∣": "Divides",
            "∈": "Element",
        }
        if self.peek().kind == "COLON":
            self.consume()
            rhs = self.parse_iff()
            return self._wrap(["HasType", lhs, rhs], lo, self.peek().lo)
        if self.peek().kind == "OP" and self.peek().val in rel_map:
            op_tok = self.consume()
            rhs = self.parse_add()
            return self._wrap([rel_map[op_tok.val], lhs, rhs], lo, self.peek().lo)
        return lhs

    def parse_add(self) -> MathJson:
        lo = self.peek().lo
        lhs = self.parse_mul()
        while self.peek().kind == "OP" and self.peek().val in ("+", "-"):
            op = self.consume().val
            rhs = self.parse_mul()
            if op == "+":
                raw_l, _ = unwrap_mathjson(lhs)
                if isinstance(raw_l, list) and raw_l and raw_l[0] == "Add" and not self.include_spans:
                    lhs = ["Add", *raw_l[1:], rhs]
                else:
                    lhs = self._wrap(["Add", lhs, rhs], lo, self.peek().lo)
            else:
                lhs = self._wrap(["Subtract", lhs, rhs], lo, self.peek().lo)
        return lhs

    def parse_mul(self) -> MathJson:
        lo = self.peek().lo
        lhs = self.parse_unary()
        while True:
            t = self.peek()
            if t.kind == "OP" and t.val in ("*", "/"):
                self.consume()
                rhs = self.parse_unary()
                if t.val == "*":
                    raw_l, _ = unwrap_mathjson(lhs)
                    if isinstance(raw_l, list) and raw_l and raw_l[0] == "Multiply" and not self.include_spans:
                        lhs = ["Multiply", *raw_l[1:], rhs]
                    else:
                        lhs = self._wrap(["Multiply", lhs, rhs], lo, self.peek().lo)
                else:
                    lhs = self._wrap(["Divide", lhs, rhs], lo, self.peek().lo)
                continue
            raw_l, _ = unwrap_mathjson(lhs)
            if isinstance(raw_l, (int, float)) and t.kind in ("SYM", "LP", "CMD"):
                rhs = self.parse_power()
                lhs = self._wrap(["Multiply", lhs, rhs], lo, self.peek().lo)
                continue
            if (
                isinstance(raw_l, list)
                and raw_l
                and (
                    t.kind == "LP"
                    or (
                        t.kind in ("SYM", "CMD")
                        and raw_l[0] in ("Multiply", "Power", "Add", "Subtract", "Divide", "Sqrt")
                    )
                )
            ):
                rhs = self.parse_power()
                if raw_l[0] == "Multiply" and not self.include_spans:
                    lhs = ["Multiply", *raw_l[1:], rhs]
                else:
                    lhs = self._wrap(["Multiply", lhs, rhs], lo, self.peek().lo)
                continue
            break
        return lhs

    def parse_unary(self) -> MathJson:
        if self.peek().kind == "OP" and self.peek().val == "-":
            tok = self.consume()
            inner = self.parse_unary()
            if isinstance(inner, int):
                return -inner
            return self._wrap(["Negate", inner], tok.lo, self.peek().lo)
        if self.peek().kind == "OP" and self.peek().val == "+":
            self.consume()
            return self.parse_unary()
        return self.parse_application()

    def parse_application(self) -> MathJson:
        lo = self.peek().lo
        base = self.parse_power()
        raw_b, _ = unwrap_mathjson(base)
        if isinstance(raw_b, str) and raw_b not in (
            "True",
            "False",
            "Integers",
            "NaturalNumbers",
            "Rationals",
            "RealNumbers",
        ):
            # Explicit `f(x, y)` call
            if self.peek().kind == "LP":
                self.consume()
                args: list[MathJson] = []
                if self.peek().kind != "RP":
                    args.append(self.parse_iff())
                    while self.peek().kind == "COMMA":
                        self.consume()
                        args.append(self.parse_iff())
                if self.peek().kind == "RP":
                    self.consume()
                head = _FUNC_HEAD_MAP.get(raw_b, raw_b)
                return self._wrap([head, *args], lo, self.peek().lo)
            # Lean curried application: `MathWars.sumOdds n` or `h 1 1`
            curried_args: list[MathJson] = []
            while self.peek().kind in ("SYM", "NUM", "LP") and (
                raw_b in _KNOWN_FUNCTIONS or "." in raw_b or raw_b.startswith("h") or len(raw_b) > 1
            ):
                if self.peek().kind == "LP":
                    self.consume()
                    arg = self.parse_iff()
                    if self.peek().kind == "RP":
                        self.consume()
                    curried_args.append(arg)
                else:
                    curried_args.append(self.parse_atom())
            if curried_args:
                head = _FUNC_HEAD_MAP.get(raw_b, raw_b)
                return self._wrap([head, *curried_args], lo, self.peek().lo)
        return base

    def parse_power(self) -> MathJson:
        lo = self.peek().lo
        base = self.parse_atom()
        if self.peek().kind == "OP" and self.peek().val == "^":
            self.consume()
            exp = self.parse_unary()
            return self._wrap(["Power", base, exp], lo, self.peek().lo)
        return base

    def parse_atom(self) -> MathJson:
        tok = self.peek()
        if tok.kind == "CMD":
            self.consume()
            if tok.val == "frac":
                num = self.parse_atom()
                den = self.parse_atom()
                return self._wrap(["Divide", num, den], tok.lo, self.peek().lo)
            if tok.val == "sqrt":
                arg = self.parse_atom()
                return self._wrap(["Sqrt", arg], tok.lo, self.peek().lo)
            if tok.val == "mathbb":
                arg = self.parse_atom()
                raw_arg, _ = unwrap_mathjson(arg)
                bb_map = {
                    "N": "NaturalNumbers",
                    "Z": "Integers",
                    "Q": "Rationals",
                    "R": "RealNumbers",
                }
                return bb_map.get(str(raw_arg), str(raw_arg))
            if tok.val in ("text", "mathrm", "operatorname"):
                return self.parse_atom()
            return tok.val
        if tok.kind == "NUM":
            self.consume()
            if "." in tok.val:
                return float(tok.val)
            return make_int_node(int(tok.val))
        if tok.kind == "SYM":
            self.consume()
            mapped = _TYPE_SYMBOLS.get(tok.val)
            if mapped is not None:
                return mapped
            # Subscript notation like `x_1` -> `["Subscript", "x", 1]`
            if "_" in tok.val and not tok.val.startswith("_"):
                base_s, sub_s = tok.val.split("_", 1)
                if base_s and sub_s.isdigit():
                    return self._wrap(["Subscript", base_s, int(sub_s)], tok.lo, tok.hi)
            return tok.val
        if tok.kind == "LP":
            self.consume()
            inner = self.parse_iff()
            if self.peek().kind == "RP":
                self.consume()
            return inner
        if tok.kind == "LA":
            self.consume()
            items: list[MathJson] = []
            if self.peek().kind != "RA":
                items.append(self.parse_iff())
                while self.peek().kind == "COMMA":
                    self.consume()
                    items.append(self.parse_iff())
            if self.peek().kind == "RA":
                self.consume()
            return self._wrap(["Tuple", *items], tok.lo, self.peek().lo)
        if tok.kind == "QUANT":
            return self.parse_quantifier()
        self.consume()
        return tok.val or "Nothing"


def expr_to_mathjson(text: str, *, include_spans: bool = False) -> MathJson:
    """Parse a Fitch, Lean 4, or LaTeX mathematical expression into normative MathJSON."""
    raw = (text or "").strip()
    if not raw:
        return "Nothing"
    try:
        tokens = _tokenize(raw)
        return _MathJsonParser(tokens, include_spans=include_spans).parse()
    except Exception:
        return raw


def sympy_to_mathjson(expr: Any) -> MathJson:
    """Convert a SymPy object directly into normative MathJSON (exact rationals & BigInts preserved)."""
    if isinstance(expr, (list, tuple)):
        return ["List", *[sympy_to_mathjson(x) for x in expr]]
    if isinstance(expr, sp.Integer):
        return make_int_node(int(expr))
    if isinstance(expr, int):
        return make_int_node(expr)
    if isinstance(expr, sp.Rational) and not isinstance(expr, sp.Integer):
        return ["Rational", make_int_node(int(expr.p)), make_int_node(int(expr.q))]
    if isinstance(expr, sp.Float):
        return round(float(expr), 8)
    if isinstance(expr, float):
        return round(expr, 8)
    if expr is sp.pi:
        return "Pi"
    if expr is sp.E:
        return "ExponentialE"
    if isinstance(expr, sp.Symbol):
        return expr.name
    if isinstance(expr, sp.Add):
        pos_terms: list[MathJson] = []
        neg_terms: list[MathJson] = []
        for a in expr.args:
            coeff, rest = a.as_coeff_Mul()
            if coeff < 0:
                neg_terms.append(sympy_to_mathjson(-a))
            else:
                mj_a = sympy_to_mathjson(a)
                if isinstance(mj_a, list) and len(mj_a) == 2 and mj_a[0] == "Negate":
                    neg_terms.append(mj_a[1])
                else:
                    pos_terms.append(mj_a)
        if not pos_terms and neg_terms:
            neg_sum: MathJson = neg_terms[0] if len(neg_terms) == 1 else ["Add", *neg_terms]
            return ["Negate", neg_sum]
        acc: MathJson = pos_terms[0] if len(pos_terms) == 1 else ["Add", *pos_terms]
        for nt in neg_terms:
            acc = ["Subtract", acc, nt]
        return acc
    if isinstance(expr, sp.Mul):
        num, den = expr.as_numer_denom()
        if den != 1:
            return ["Divide", sympy_to_mathjson(num), sympy_to_mathjson(den)]
        if expr.args and expr.args[0] == -1:
            rest = sp.Mul(*expr.args[1:])
            return ["Negate", sympy_to_mathjson(rest)]
        return ["Multiply", *[sympy_to_mathjson(a) for a in expr.args]]
    if isinstance(expr, sp.Pow):
        base, exp = expr.args
        if exp == sp.Rational(1, 2):
            return ["Sqrt", sympy_to_mathjson(base)]
        if isinstance(exp, sp.Integer) and int(exp) < 0:
            pos_pow = base ** (-int(exp))
            return ["Divide", 1, sympy_to_mathjson(pos_pow)]
        return ["Power", sympy_to_mathjson(base), sympy_to_mathjson(exp)]
    if isinstance(expr, sp.Function):
        fname = type(expr).__name__
        head = _FUNC_HEAD_MAP.get(fname, fname)
        return [head, *[sympy_to_mathjson(a) for a in expr.args]]
    return expr_to_mathjson(str(expr))


def mathjson_to_sympy(node: MathJson, symbols: Mapping[str, sp.Symbol] | None = None) -> sp.Expr:
    """Lower a recursive-descent `MathJSON` algebraic AST directly into a SymPy expression (zero `eval`)."""
    core, _ = unwrap_mathjson(node)
    if isinstance(core, bool):
        raise ValueError("Boolean literal is not an algebraic expression")
    if isinstance(core, int):
        return sp.Integer(core)
    if isinstance(core, float):
        return sp.Rational(str(core))
    if isinstance(core, str):
        if core == "Pi":
            return sp.pi
        if core == "ExponentialE":
            return sp.E
        if symbols and core in symbols:
            return symbols[core]
        if core in ("Nothing", "True", "False", *_CONST_LEAN):
            raise ValueError(f"Non-algebraic symbol {core!r}")
        return sp.Symbol(core, real=True)
    if not isinstance(core, list) or not core:
        raise ValueError("Invalid MathJSON expression")

    head = str(core[0])
    args = core[1:]
    if head == "HasType" and len(args) == 2:
        return mathjson_to_sympy(args[0], symbols)
    if head == "Negate" and len(args) == 1:
        return -mathjson_to_sympy(args[0], symbols)
    if head == "Add":
        return sp.Add(*[mathjson_to_sympy(a, symbols) for a in args])
    if head == "Subtract" and len(args) == 2:
        return mathjson_to_sympy(args[0], symbols) - mathjson_to_sympy(args[1], symbols)
    if head == "Multiply":
        return sp.Mul(*[mathjson_to_sympy(a, symbols) for a in args])
    if head in ("Divide", "Rational") and len(args) == 2:
        return mathjson_to_sympy(args[0], symbols) / mathjson_to_sympy(args[1], symbols)
    if head == "Power" and len(args) == 2:
        return mathjson_to_sympy(args[0], symbols) ** mathjson_to_sympy(args[1], symbols)
    if head == "Sqrt" and len(args) == 1:
        return sp.sqrt(mathjson_to_sympy(args[0], symbols))
    unary_fn_map: dict[str, Any] = {
        "Sin": sp.sin,
        "Cos": sp.cos,
        "Tan": sp.tan,
        "Exp": sp.exp,
        "Log": sp.log,
        "Ln": sp.log,
        "Abs": sp.Abs,
        "Floor": sp.floor,
        "Ceil": sp.ceiling,
        "factorial": sp.factorial,
    }
    if head in unary_fn_map and len(args) == 1:
        return unary_fn_map[head](mathjson_to_sympy(args[0], symbols))
    raise ValueError(f"Unsupported algebraic operator {head!r}")


# --- Structured Lean 4 Theorem Signature Parser & AST -> LaTeX Projection ---


@dataclass(frozen=True)
class SignatureBinder:
    """One parsed `(x y : T)` or `{P Q : Prop}` binder from a Lean 4 theorem signature."""

    implicit: bool
    names: tuple[str, ...]
    type_str: str
    type_math_json: MathJson


@dataclass(frozen=True)
class ParsedSignature:
    """Complete parsed Lean 4 theorem signature (`binders` + `goal_str` + `goal_math_json`)."""

    binders: tuple[SignatureBinder, ...]
    goal_str: str
    goal_math_json: MathJson


def _strip_trailing_assign_by(text: str) -> str:
    """Strip any trailing top-level `:= ...` suffix using balanced delimiter tracking."""
    depth = 0
    s = text.strip()
    for idx in range(len(s)):
        ch = s[idx]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(":=", idx):
            return s[:idx].strip()
    return s


def parse_lean_signature(signature: str) -> ParsedSignature:
    """Parse `{P Q : Prop} (h : P ∧ (Q ∨ R)) : Goal` into `ParsedSignature` without regexes."""
    s = _strip_trailing_assign_by(signature or "")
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

    binders: list[SignatureBinder] = []
    n = len(binders_str)
    i = 0
    while i < n:
        ch = binders_str[i]
        if ch not in "({":
            i += 1
            continue
        implicit = ch == "{"
        close_ch = "}" if implicit else ")"
        sub_depth = 0
        j = i
        colon_pos = -1
        while j < n:
            c = binders_str[j]
            if c in "([{⟨":
                sub_depth += 1
            elif c in ")]}⟩":
                sub_depth -= 1
                if sub_depth == 0 and c == close_ch:
                    break
            elif c == ":" and sub_depth == 1 and colon_pos < 0:
                colon_pos = j
            j += 1
        if colon_pos > i + 1 and j < n:
            names_tuple = tuple(nm.strip() for nm in binders_str[i + 1 : colon_pos].split() if nm.strip())
            typ_s = binders_str[colon_pos + 1 : j].strip()
            if names_tuple and typ_s:
                binders.append(
                    SignatureBinder(
                        implicit=implicit,
                        names=names_tuple,
                        type_str=typ_s,
                        type_math_json=expr_to_mathjson(typ_s),
                    )
                )
        i = j + 1

    goal_mj = expr_to_mathjson(goal_str) if goal_str else "Nothing"
    return ParsedSignature(binders=tuple(binders), goal_str=goal_str, goal_math_json=goal_mj)


def signature_to_latex(signature: str) -> str:
    """Project a Lean 4 theorem signature into KaTeX LaTeX strictly from its parsed `MathJSON` ASTs."""
    parsed = parse_lean_signature(signature)
    parts: list[str] = []
    for b in parsed.binders:
        names_tex = r"\,".join(mathjson_to_latex(nm) for nm in b.names)
        typ_tex = mathjson_to_latex(b.type_math_json)
        if b.implicit:
            parts.append(rf"\{{{names_tex} : {typ_tex}\}}")
        else:
            parts.append(f"({names_tex} : {typ_tex})")
    goal_tex = mathjson_to_latex(parsed.goal_math_json)
    if parts:
        return r"\;".join(parts) + rf" \vdash {goal_tex}"
    return rf"\vdash {goal_tex}"


# --- Projections: MathJSON -> LaTeX / Lean 4 / Fitch ---

_PREC: dict[str, int] = {
    "ForAll": 10,
    "Exists": 10,
    "HasType": 12,
    "Assign": 12,
    "Equivalent": 15,
    "Implies": 20,
    "Or": 30,
    "And": 35,
    "Not": 75,
    "Equal": 40,
    "NotEqual": 40,
    "Less": 40,
    "LessEqual": 40,
    "Greater": 40,
    "GreaterEqual": 40,
    "Divides": 40,
    "Element": 40,
    "Add": 50,
    "Subtract": 50,
    "Multiply": 60,
    "Divide": 60,
    "Rational": 60,
    "Negate": 70,
    "Power": 80,
}

_CONST_LATEX: dict[str, str] = {
    "NaturalNumbers": r"\mathbb{N}",
    "Integers": r"\mathbb{Z}",
    "Rationals": r"\mathbb{Q}",
    "RealNumbers": r"\mathbb{R}",
    "Booleans": r"\mathrm{Prop}",
    "True": r"\top",
    "False": r"\bot",
    "Pi": r"\pi",
    "ExponentialE": "e",
    "Nothing": "",
}

_CONST_LEAN: dict[str, str] = {
    "NaturalNumbers": "Nat",
    "Integers": "Int",
    "Rationals": "Rat",
    "RealNumbers": "Real",
    "Booleans": "Prop",
    "True": "True",
    "False": "False",
    "Pi": "pi",
    "ExponentialE": "e",
    "Nothing": "",
}


def _paren_if(s: str, child_prec: int, parent_prec: int) -> str:
    return f"({s})" if child_prec < parent_prec else s


def mathjson_to_latex(node: MathJson, parent_prec: int = 0) -> str:
    """Project normative MathJSON into clean AI-Studio / KaTeX compatible LaTeX."""
    core, _ = unwrap_mathjson(node)
    if isinstance(core, (int, float)):
        return str(core)
    if isinstance(core, str):
        if core in _CONST_LATEX:
            return _CONST_LATEX[core]
        if len(core) > 1 and not core.startswith("\\"):
            clean = core.replace("MathWars.", "")
            return rf"\mathrm{{{clean}}}" if len(clean) > 2 else clean
        return core
    if not isinstance(core, list) or not core:
        return str(core)

    head = str(core[0])
    args = core[1:]
    prec = _PREC.get(head, 90)

    if head in ("Divide", "Rational") and len(args) == 2:
        return rf"\frac{{{mathjson_to_latex(args[0])}}}{{{mathjson_to_latex(args[1])}}}"
    if head == "Sqrt" and len(args) == 1:
        return rf"\sqrt{{{mathjson_to_latex(args[0])}}}"
    if head == "Power" and len(args) == 2:
        b = mathjson_to_latex(args[0], prec)
        e = mathjson_to_latex(args[1], 0)
        return f"{b}^{{{e}}}"
    if head == "Subscript" and len(args) == 2:
        return f"{mathjson_to_latex(args[0], 90)}_{{{mathjson_to_latex(args[1], 0)}}}"
    if head == "Negate" and len(args) == 1:
        return _paren_if(f"-{mathjson_to_latex(args[0], prec)}", prec, parent_prec)
    if head == "Not" and len(args) == 1:
        return _paren_if(rf"\neg {mathjson_to_latex(args[0], prec)}", prec, parent_prec)

    infix_latex = {
        "Add": " + ",
        "Subtract": " - ",
        "Multiply": r" \cdot ",
        "Equal": " = ",
        "Assign": " := ",
        "NotEqual": r" \ne ",
        "Less": " < ",
        "LessEqual": r" \le ",
        "Greater": " > ",
        "GreaterEqual": r" \ge ",
        "Divides": r" \mid ",
        "Element": r" \in ",
        "HasType": " : ",
        "And": r" \land ",
        "Or": r" \lor ",
        "Implies": r" \to ",
        "Equivalent": r" \leftrightarrow ",
    }
    if head in infix_latex and len(args) >= 2:
        sep = infix_latex[head]
        rendered = sep.join(mathjson_to_latex(a, prec) for a in args)
        return _paren_if(rendered, prec, parent_prec)
    if head in ("ForAll", "Exists") and len(args) == 2:
        q = r"\forall " if head == "ForAll" else r"\exists "
        return _paren_if(f"{q}{mathjson_to_latex(args[0])}, {mathjson_to_latex(args[1])}", prec, parent_prec)
    if head == "Tuple":
        inner = ", ".join(mathjson_to_latex(a) for a in args)
        return rf"\langle {inner} \rangle"
    if head == "List":
        inner = ", ".join(mathjson_to_latex(a) for a in args)
        return f"[{inner}]"

    fn_tex = mathjson_to_latex(head)
    arg_tex = ", ".join(mathjson_to_latex(a) for a in args)
    return f"{fn_tex}({arg_tex})"


def mathjson_to_lean(node: MathJson, parent_prec: int = 0) -> str:
    """Project normative MathJSON into valid Lean 4 expression syntax."""
    core, _ = unwrap_mathjson(node)
    if isinstance(core, (int, float)):
        return str(core)
    if isinstance(core, str):
        return _CONST_LEAN.get(core, core)
    if not isinstance(core, list) or not core:
        return str(core)

    head = str(core[0])
    args = core[1:]
    prec = _PREC.get(head, 90)

    if head in ("Divide", "Rational") and len(args) == 2:
        return _paren_if(
            f"{mathjson_to_lean(args[0], prec)} / {mathjson_to_lean(args[1], prec + 1)}", prec, parent_prec
        )
    if head == "Power" and len(args) == 2:
        exp_u, _ = unwrap_mathjson(args[1])
        if exp_u == 2:
            mul_prec = _PREC["Multiply"]
            b_str = mathjson_to_lean(args[0], mul_prec)
            return _paren_if(f"{b_str} * {b_str}", mul_prec, parent_prec)
        return _paren_if(
            f"{mathjson_to_lean(args[0], prec)} ^ {mathjson_to_lean(args[1], prec + 1)}", prec, parent_prec
        )
    if head == "Negate" and len(args) == 1:
        return _paren_if(f"-{mathjson_to_lean(args[0], prec)}", prec, parent_prec)
    if head == "Not" and len(args) == 1:
        return _paren_if(f"¬{mathjson_to_lean(args[0], prec)}", prec, parent_prec)

    infix_lean = {
        "Add": " + ",
        "Subtract": " - ",
        "Multiply": " * ",
        "Equal": " = ",
        "Assign": " := ",
        "NotEqual": " ≠ ",
        "Less": " < ",
        "LessEqual": " ≤ ",
        "Greater": " > ",
        "GreaterEqual": " ≥ ",
        "Divides": " ∣ ",
        "Element": " : ",
        "HasType": " : ",
        "And": " ∧ ",
        "Or": " ∨ ",
        "Implies": " → ",
        "Equivalent": " ↔ ",
    }
    if head in infix_lean and len(args) >= 2:
        sep = infix_lean[head]
        parts: list[str] = []
        for idx, a in enumerate(args):
            child_prec = (
                (prec + 1 if idx == 0 else prec)
                if head == "Implies"
                else ((prec + 1 if idx > 0 else prec) if head == "Subtract" else prec)
            )
            parts.append(mathjson_to_lean(a, child_prec))
        rendered = sep.join(parts)
        return _paren_if(rendered, prec, parent_prec)
    if head in ("ForAll", "Exists") and len(args) == 2:
        q = "∀ " if head == "ForAll" else "∃ "
        b_core, _ = unwrap_mathjson(args[0])
        if isinstance(b_core, list) and b_core and b_core[0] == "Tuple":
            b_str = " ".join(f"({mathjson_to_lean(x)})" for x in b_core[1:])
        else:
            b_str = mathjson_to_lean(args[0])
        return _paren_if(f"{q}{b_str}, {mathjson_to_lean(args[1])}", prec, parent_prec)
    if head == "Tuple":
        return "⟨" + ", ".join(mathjson_to_lean(a) for a in args) + "⟩"
    arg_str = " ".join(mathjson_to_lean(a, 95) for a in args)
    return f"{head} {arg_str}".strip()


def negate_mathjson(node: MathJson) -> MathJson:
    """Constructively invert a proposition in MathJSON (cancelling double negation)."""
    core, _ = unwrap_mathjson(node)
    if isinstance(core, list) and core:
        head = core[0]
        if head == "Not" and len(core) == 2:
            return core[1]
        if head == "Equal" and len(core) == 3:
            return ["NotEqual", core[1], core[2]]
        if head == "NotEqual" and len(core) == 3:
            return ["Equal", core[1], core[2]]
        if head == "LessEqual" and len(core) == 3:
            return ["Greater", core[1], core[2]]
        if head == "Less" and len(core) == 3:
            return ["GreaterEqual", core[1], core[2]]
        if head == "GreaterEqual" and len(core) == 3:
            return ["Less", core[1], core[2]]
        if head == "Greater" and len(core) == 3:
            return ["LessEqual", core[1], core[2]]
    return ["Not", node]


# --- Exact Rational + Boolean Evaluator ---


class UndecidableTermError(Exception):
    """Raised when an expression contains uninterpreted symbols or quantifiers outside finite domains."""


def collect_free_symbols(node: MathJson, bound: set[str] | None = None) -> set[str]:
    """Collect free value/proposition variable names appearing in a MathJSON node."""
    b = set(bound or ())
    core, _ = unwrap_mathjson(node)
    if isinstance(core, (int, float)):
        return set()
    if isinstance(core, str):
        if core in _CONST_LEAN or core in _KNOWN_FUNCTIONS or "." in core:
            return set()
        return set() if core in b else {core}
    if isinstance(core, list) and core:
        head = str(core[0])
        if head in ("ForAll", "Exists") and len(core) == 3:
            b_syms = _extract_binder_names(core[1])
            return collect_free_symbols(core[2], b | b_syms)
        if head in ("HasType", "Element") and len(core) == 3:
            return collect_free_symbols(core[1], b)
        out: set[str] = set()
        for arg in core[1:]:
            out |= collect_free_symbols(arg, b)
        return out
    return set()


def _extract_binder_names(bnode: MathJson) -> set[str]:
    core, _ = unwrap_mathjson(bnode)
    if isinstance(core, str):
        return {core}
    if isinstance(core, list) and core:
        if core[0] == "Element" and len(core) >= 2 and isinstance(core[1], str):
            return {core[1]}
        if core[0] == "Tuple":
            out: set[str] = set()
            for item in core[1:]:
                out |= _extract_binder_names(item)
            return out
    return set()


def _eval_builtin_helper(head: str, args: list[Fraction | bool]) -> Fraction | bool:
    if head in ("MathWars.sumTo", "sumTo") and len(args) == 1:
        n = int(args[0])
        if n < 0 or Fraction(n) != args[0]:
            raise UndecidableTermError("sumTo expects Nat")
        return Fraction(n * (n + 1) // 2)
    if head in ("MathWars.sumOdds", "sumOdds") and len(args) == 1:
        n = int(args[0])
        if n < 0 or Fraction(n) != args[0]:
            raise UndecidableTermError("sumOdds expects Nat")
        return Fraction(n * n)
    if head in ("MathWars.eulerPoly", "eulerPoly") and len(args) == 1:
        n = int(args[0])
        if n < 0 or Fraction(n) != args[0]:
            raise UndecidableTermError("eulerPoly expects Nat")
        return Fraction(n * n + n + 41)
    if head == "Abs" and len(args) == 1 and isinstance(args[0], Fraction):
        return abs(args[0])
    raise UndecidableTermError(f"Uninterpreted function {head}")


def eval_mathjson_exact(
    node: MathJson,
    env: dict[str, Fraction | bool],
    *,
    quant_grid: tuple[int, ...] = (0, 1, -1, 2, -2, 3, -3, 40),
) -> Fraction | bool:
    """Evaluate a MathJSON expression in exact arbitrary-precision `Fraction` / `bool` arithmetic.

    Never uses IEEE-754 floats for equality/inequality truth checks, guaranteeing zero
    floating-point false countermodels.
    """
    core, _ = unwrap_mathjson(node)
    if isinstance(core, bool):
        return core
    if isinstance(core, int):
        return Fraction(core)
    if isinstance(core, float):
        return Fraction(str(core))
    if isinstance(core, str):
        if core == "True":
            return True
        if core == "False":
            return False
        if core in env:
            return env[core]
        raise UndecidableTermError(f"Unbound symbol {core!r}")

    if not isinstance(core, list) or not core:
        raise UndecidableTermError("Invalid MathJSON node")

    head = str(core[0])
    args = core[1:]

    if head == "HasType" and len(args) == 2:
        return eval_mathjson_exact(args[0], env, quant_grid=quant_grid)

    if head == "Rational" and len(args) == 2:
        p = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        q = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if not isinstance(p, Fraction) or not isinstance(q, Fraction) or q == 0:
            raise UndecidableTermError("Division by zero or non-numeric rational")
        return p / q

    if head == "Negate" and len(args) == 1:
        v = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        if isinstance(v, bool) or not isinstance(v, Fraction):
            raise UndecidableTermError("Negate expects number")
        return -v

    if head == "Add":
        acc = Fraction(0)
        for a in args:
            v = eval_mathjson_exact(a, env, quant_grid=quant_grid)
            if isinstance(v, bool) or not isinstance(v, Fraction):
                raise UndecidableTermError("Add expects number")
            acc += v
        return acc

    if head == "Subtract" and len(args) == 2:
        a = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        b = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if isinstance(a, bool) or isinstance(b, bool):
            raise UndecidableTermError("Subtract expects numbers")
        return a - b

    if head == "Multiply":
        acc = Fraction(1)
        for a in args:
            v = eval_mathjson_exact(a, env, quant_grid=quant_grid)
            if isinstance(v, bool) or not isinstance(v, Fraction):
                raise UndecidableTermError("Multiply expects number")
            acc *= v
        return acc

    if head == "Divide" and len(args) == 2:
        a = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        b = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if isinstance(a, bool) or isinstance(b, bool) or b == 0:
            raise UndecidableTermError("Division by zero")
        return a / b

    if head == "Power" and len(args) == 2:
        a = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        b = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if isinstance(a, bool) or isinstance(b, bool) or b.denominator != 1 or abs(int(b)) > 64:
            raise UndecidableTermError("Non-integer or oversized exponent")
        exp_i = int(b)
        if exp_i < 0 and a == 0:
            raise UndecidableTermError("0 to negative power")
        return a**exp_i

    # Relations
    if head in ("Equal", "NotEqual", "Less", "LessEqual", "Greater", "GreaterEqual", "Divides") and len(args) == 2:
        a = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        b = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if head == "Equal":
            return a == b
        if head == "NotEqual":
            return a != b
        if isinstance(a, bool) or isinstance(b, bool):
            raise UndecidableTermError("Order/divisibility requires numbers")
        if head == "Less":
            return a < b
        if head == "LessEqual":
            return a <= b
        if head == "Greater":
            return a > b
        if head == "GreaterEqual":
            return a >= b
        if head == "Divides":
            if a.denominator != 1 or b.denominator != 1:
                raise UndecidableTermError("Divides expects integers")
            ai, bi = int(a), int(b)
            return (bi == 0) if ai == 0 else (bi % ai == 0)

    # Boolean connectives
    if head == "Not" and len(args) == 1:
        v = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        if not isinstance(v, bool):
            raise UndecidableTermError("Not expects bool")
        return not v

    if head == "And":
        for a in args:
            v = eval_mathjson_exact(a, env, quant_grid=quant_grid)
            if not isinstance(v, bool):
                raise UndecidableTermError("And expects bool")
            if not v:
                return False
        return True

    if head == "Or":
        for a in args:
            v = eval_mathjson_exact(a, env, quant_grid=quant_grid)
            if not isinstance(v, bool):
                raise UndecidableTermError("Or expects bool")
            if v:
                return True
        return False

    if head == "Implies" and len(args) == 2:
        a = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        if not isinstance(a, bool):
            raise UndecidableTermError("Implies expects bool")
        if not a:
            return True
        b = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if not isinstance(b, bool):
            raise UndecidableTermError("Implies expects bool")
        return b

    if head == "Equivalent" and len(args) == 2:
        a = eval_mathjson_exact(args[0], env, quant_grid=quant_grid)
        b = eval_mathjson_exact(args[1], env, quant_grid=quant_grid)
        if not isinstance(a, bool) or not isinstance(b, bool):
            raise UndecidableTermError("Equivalent expects bool")
        return a == b

    if head == "HasType" and len(args) == 2:
        # `h : P` evaluates the proposition `P`
        return eval_mathjson_exact(args[1], env, quant_grid=quant_grid)

    if head == "ForAll" and len(args) == 2:
        # Bounded Popperian falsification check: can refute ∀, never falsely claims universal proof
        b_specs = _extract_binder_domains(args[0])
        if not b_specs or len(b_specs) > 2:
            raise UndecidableTermError("Quantifier arity outside bounded check")
        import itertools

        grids = [
            tuple(x for x in quant_grid if x >= 0) if dom == "NaturalNumbers" else quant_grid for _, dom in b_specs
        ]
        for combo in itertools.product(*grids):
            sub_env = dict(env)
            for (vname, _), val in zip(b_specs, combo):
                sub_env[vname] = Fraction(val)
            res = eval_mathjson_exact(args[1], sub_env, quant_grid=quant_grid)
            if res is False:
                return False
        raise UndecidableTermError("Bounded grid passed; universal truth remains unproved until Lean kernel")

    eval_args = [eval_mathjson_exact(a, env, quant_grid=quant_grid) for a in args]
    return _eval_builtin_helper(head, eval_args)


def _extract_binder_domains(bnode: MathJson) -> list[tuple[str, str]]:
    core, _ = unwrap_mathjson(bnode)
    if isinstance(core, str):
        return [(core, "Integers")]
    if isinstance(core, list) and core:
        if core[0] == "Element" and len(core) == 3 and isinstance(core[1], str):
            return [(core[1], str(core[2]))]
        if core[0] == "Tuple":
            out: list[tuple[str, str]] = []
            for item in core[1:]:
                out.extend(_extract_binder_domains(item))
            return out
    return []


# --- lean-beam (`Beam/LSP/Lib/Goal.lean`) ProofState / Goal / GoalHyp Schema ---


def make_beam_goal(
    *,
    target: str,
    hyps: list[dict[str, Any]] | None = None,
    user_name: str | None = None,
    goal_prefix: str = "⊢ ",
) -> dict[str, Any]:
    """Build a `lean-beam` `Goal` object enriched with normative `MathJSON` ASTs."""
    structured_hyps: list[dict[str, Any]] = []
    for h in hyps or ():
        h_type = str(h.get("type") or "")
        structured_hyps.append(
            {
                "names": list(h.get("names") or []),
                "type": h_type,
                "type_math_json": expr_to_mathjson(h_type),
                "value": h.get("value"),
            }
        )
    return {
        "userName": user_name,
        "goalPrefix": goal_prefix,
        "target": target,
        "target_math_json": expr_to_mathjson(target),
        "hyps": structured_hyps,
    }


def parse_lean_unsolved_goals_to_beam(raw_text: str) -> dict[str, Any]:
    """Parse Lean 4 / `lean-beam` goal output into `Beam.LSP.Lib.ProofState` (`{"goals": [...]}`)."""
    text = (raw_text or "").strip()
    if not text:
        return {"goals": []}
    if text.lower().startswith("unsolved goals"):
        cleaned = text[len("unsolved goals") :].strip()
    else:
        cleaned = text
    if not cleaned:
        return {"goals": []}

    blocks: list[list[str]] = []
    cur_block: list[str] = []
    for raw_ln in cleaned.splitlines():
        s = raw_ln.strip()
        if not s:
            if cur_block:
                blocks.append(cur_block)
                cur_block = []
        else:
            cur_block.append(s)
    if cur_block:
        blocks.append(cur_block)

    goals: list[dict[str, Any]] = []
    for lines in blocks:
        if not lines:
            continue
        user_name: str | None = None
        if lines[0].startswith("case "):
            user_name = lines.pop(0)[5:].strip()
        hyps: list[dict[str, Any]] = []
        target = ""
        for ln in lines:
            if "⊢" in ln:
                target = ln.split("⊢", 1)[1].strip()
            elif ":" in ln:
                lhs, rhs = ln.split(":", 1)
                val_part: str | None = None
                typ_part = rhs.strip()
                if ":=" in typ_part:
                    t_s, v_s = typ_part.split(":=", 1)
                    typ_part, val_part = t_s.strip(), v_s.strip()
                names = [n for n in lhs.strip().split() if n]
                if names:
                    hyps.append({"names": names, "type": typ_part, "value": val_part})
        if target:
            goals.append(make_beam_goal(target=target, hyps=hyps, user_name=user_name))
    return {"goals": goals}


def enrich_beam_proof_state(raw_ps: dict[str, Any] | None) -> dict[str, Any]:
    """Normalize a real `lean-beam` `proof_state` JSON dict (`goal_prefix` / `user_name`) with `MathJSON` ASTs."""
    if not isinstance(raw_ps, dict):
        return {"goals": []}
    out_goals: list[dict[str, Any]] = []
    for g in raw_ps.get("goals") or ():
        if not isinstance(g, dict):
            continue
        out_goals.append(
            make_beam_goal(
                target=str(g.get("target") or ""),
                hyps=list(g.get("hyps") or []),
                user_name=g.get("userName") or g.get("user_name"),
                goal_prefix=str(g.get("goalPrefix") or g.get("goal_prefix") or "⊢ "),
            )
        )
    return {"goals": out_goals}

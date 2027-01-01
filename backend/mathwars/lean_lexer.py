"""Rui Ueyama (#day38 / #day43) character-stream Lean 4 lexer & statement parser.

Replaces ad-hoc regular expressions across Lean tactic parsing, proof alpha-canonicalization,
static safety checks, and workspace declaration indexing with a single character-by-character
scanner supporting nested `/- ... -/` block comments, string literals, guillemet identifiers,
and balanced delimiter depth tracking.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class LeanToken:
    """One lexical token from Lean 4 / Fitch source with exact 1-indexed `(line, col)` and byte span."""

    kind: str  # "IDENT" | "NUM" | "OP" | "PUNCT" | "STR" | "CMD" | "EOF"
    val: str
    line: int
    col: int
    lo: int
    hi: int


_GREEK_AND_MATH_LETTERS = frozenset("ℕℤℚℝ⊤⊥")
_OPEN_DELIMS = frozenset("([{⟨")
_CLOSE_DELIMS = frozenset(")]}⟩")
_PUNCT_CHARS = frozenset("()[]{}⟨⟩,;|·")
_MULTI_OPS: tuple[str, ...] = (
    "<->",
    ":=",
    "=>",
    "->",
    "/\\",
    "\\/",
    "<=",
    ">=",
    "!=",
    "==",
    "..",
)
_SINGLE_OPS = frozenset("+-*/^=<>:↔→∧∨¬≤≥≠∣∈∀∃")


def is_lean_ident_start(ch: str) -> bool:
    return bool(ch) and (ch.isalpha() or ch == "_" or ch in _GREEK_AND_MATH_LETTERS)


def is_lean_ident_cont(ch: str) -> bool:
    return bool(ch) and (ch.isalnum() or ch in ("_", "'") or ch in _GREEK_AND_MATH_LETTERS)


def is_lean_ident(text: str) -> bool:
    s = text.strip()
    if not s or not is_lean_ident_start(s[0]):
        return False
    return all(is_lean_ident_cont(ch) for ch in s[1:])


def parse_num_literal(text: str) -> int | float | None:
    """Parse an integer or decimal literal without regular expressions (`None` if non-numeric)."""
    s = text.strip()
    if not s:
        return None
    idx = 1 if s[0] in ("-", "+") else 0
    body = s[idx:]
    if not body:
        return None
    if body.isdigit():
        return int(s)
    if body.count(".") == 1:
        lhs, rhs = body.split(".", 1)
        if lhs.isdigit() and rhs.isdigit():
            return float(s)
    return None


def sanitize_ascii_ident(text: str, *, allow_hyphen: bool = False, replacement: str = "_") -> str:
    """Deterministically sanitize an identifier without regex character classes."""
    out: list[str] = []
    for ch in text:
        if ch.isascii() and (ch.isalnum() or ch == "_" or (allow_hyphen and ch == "-")):
            out.append(ch)
        elif replacement:
            out.append(replacement)
    return "".join(out)


def tokenize_lean(src: str, *, include_eof: bool = False) -> list[LeanToken]:
    """Tokenize Lean 4 source code character-by-character (#day38 style, nested comments supported)."""
    s = src or ""
    n = len(s)
    tokens: list[LeanToken] = []
    i = 0
    line = 1
    col = 1

    def advance(count: int = 1) -> None:
        nonlocal i, line, col
        for _ in range(count):
            if i >= n:
                return
            if s[i] == "\n":
                line += 1
                col = 1
            else:
                col += 1
            i += 1

    while i < n:
        ch = s[i]

        # Whitespace
        if ch.isspace():
            advance()
            continue

        # Single-line comment `-- ...`
        if s.startswith("--", i):
            while i < n and s[i] != "\n":
                advance()
            continue

        # Nested block comment `/- ... -/`
        if s.startswith("/-", i):
            depth = 1
            advance(2)
            while i < n and depth > 0:
                if s.startswith("/-", i):
                    depth += 1
                    advance(2)
                elif s.startswith("-/", i):
                    depth -= 1
                    advance(2)
                else:
                    advance()
            continue

        start_i, start_line, start_col = i, line, col

        # String literal `"..."`
        if ch == '"':
            advance()
            while i < n and s[i] != '"':
                if s[i] == "\\" and i + 1 < n:
                    advance(2)
                else:
                    advance()
            if i < n and s[i] == '"':
                advance()
            tokens.append(LeanToken("STR", s[start_i:i], start_line, start_col, start_i, i))
            continue

        # Guillemet escaped identifier `«...»`
        if ch == "«":
            advance()
            while i < n and s[i] != "»":
                advance()
            if i < n and s[i] == "»":
                advance()
            tokens.append(LeanToken("IDENT", s[start_i:i], start_line, start_col, start_i, i))
            continue

        # `#`-command (`#eval`, `#reduce`, `#print`, `#check`)
        if ch == "#" and i + 1 < n and is_lean_ident_start(s[i + 1]):
            advance()
            while i < n and is_lean_ident_cont(s[i]):
                advance()
            tokens.append(LeanToken("CMD", s[start_i:i], start_line, start_col, start_i, i))
            continue

        # Multi-character operators
        matched_multi = False
        for pat in _MULTI_OPS:
            if s.startswith(pat, i):
                advance(len(pat))
                tokens.append(LeanToken("OP", pat, start_line, start_col, start_i, i))
                matched_multi = True
                break
        if matched_multi:
            continue

        # Numeric literal (`123` or `12.34`)
        if ch.isdigit():
            while i < n and s[i].isdigit():
                advance()
            if i + 1 < n and s[i] == "." and s[i + 1].isdigit():
                advance()
                while i < n and s[i].isdigit():
                    advance()
            tokens.append(LeanToken("NUM", s[start_i:i], start_line, start_col, start_i, i))
            continue

        # Qualified or simple identifier (`hpq`, `x'`, `MathWars.int_am_gm`, `exact?`)
        if is_lean_ident_start(ch):
            advance()
            while i < n:
                if is_lean_ident_cont(s[i]):
                    advance()
                elif s[i] == "." and i + 1 < n and is_lean_ident_start(s[i + 1]):
                    advance()
                elif s[i] == "?" and (i + 1 == n or s[i + 1].isspace() or s[i + 1] in _PUNCT_CHARS):
                    advance()
                    break
                else:
                    break
            tokens.append(LeanToken("IDENT", s[start_i:i], start_line, start_col, start_i, i))
            continue

        # Punctuation / delimiters
        if ch in _PUNCT_CHARS:
            advance()
            tokens.append(LeanToken("PUNCT", ch, start_line, start_col, start_i, i))
            continue

        # Single-character operator
        if ch in _SINGLE_OPS:
            advance()
            tokens.append(LeanToken("OP", ch, start_line, start_col, start_i, i))
            continue

        # Any remaining Unicode symbol
        advance()
        tokens.append(LeanToken("OP", ch, start_line, start_col, start_i, i))

    if include_eof:
        tokens.append(LeanToken("EOF", "", line, col, n, n))
    return tokens


def strip_lean_comments_by_tokens(src: str) -> str:
    """Reconstruct comment-free token text via `tokenize_lean`."""
    return " ".join(t.val for t in tokenize_lean(src))


def has_lean_ident_token(src: str, target: str) -> bool:
    """Return `True` iff `target` occurs as a real `IDENT` token outside comments and strings."""
    return any(t.kind == "IDENT" and t.val == target for t in tokenize_lean(src))


def parse_lean_declarations(src: str, *, namespace_prefix: str = "") -> list[dict[str, str]]:
    """Extract top-level `(theorem | def | abbrev | lemma)` signatures via balanced token scanning."""
    toks = tokenize_lean(src)
    out: list[dict[str, str]] = []
    i = 0
    n = len(toks)
    depth = 0
    while i < n:
        t = toks[i]
        if t.val in _OPEN_DELIMS:
            depth += 1
            i += 1
            continue
        if t.val in _CLOSE_DELIMS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0 and t.kind == "IDENT" and t.val in ("theorem", "def", "abbrev", "lemma") and i + 1 < n:
            name_tok = toks[i + 1]
            if name_tok.kind == "IDENT":
                sig_start = name_tok.hi
                j = i + 2
                sub_depth = 0
                sig_end = -1
                while j < n:
                    tj = toks[j]
                    if tj.val in _OPEN_DELIMS:
                        sub_depth += 1
                    elif tj.val in _CLOSE_DELIMS:
                        sub_depth = max(0, sub_depth - 1)
                    elif sub_depth == 0 and (
                        (tj.kind == "OP" and tj.val == ":=") or (tj.kind == "IDENT" and tj.val == "where")
                    ):
                        sig_end = tj.lo
                        break
                    j += 1
                if sig_end >= sig_start:
                    raw_sig = " ".join(src[sig_start:sig_end].split())
                    nm = name_tok.val
                    full_nm = nm if nm.startswith("MathWars.") else f"{namespace_prefix}{nm}"
                    out.append({"name": full_nm, "signature": raw_sig})
                    i = j + 1
                    continue
        i += 1
    return out


# --- Structured single-line tactic statement parser (`lean_to_fitch`) ---


@dataclass(frozen=True)
class ParsedTacticStmt:
    """Structured result of parsing one Lean 4 tactic statement without regular expressions."""

    kind: (
        str  # "have_by_head" | "have" | "intro" | "by_cases" | "by_contra" | "induction_with" | "case_branch" | "other"
    )
    label: str = ""
    type_str: str = ""
    rhs_str: str = ""
    names: tuple[str, ...] = ()


def parse_tactic_stmt(line: str) -> ParsedTacticStmt:
    """Parse one Lean 4 tactic line into a `ParsedTacticStmt` via `tokenize_lean` + delimiter depth."""
    s = (line or "").strip()
    if not s:
        return ParsedTacticStmt("other")
    toks = tokenize_lean(s)
    if not toks:
        return ParsedTacticStmt("other")

    head = toks[0]

    # `| ctor b1 b2 => inline_tac`
    if head.val == "|":
        arrow_idx = -1
        depth = 0
        for idx in range(1, len(toks)):
            tv = toks[idx].val
            if tv in _OPEN_DELIMS:
                depth += 1
            elif tv in _CLOSE_DELIMS:
                depth = max(0, depth - 1)
            elif depth == 0 and tv == "=>":
                arrow_idx = idx
                break
        if arrow_idx >= 2 and toks[1].kind == "IDENT":
            ctor = toks[1].val
            binders = tuple(t.val for t in toks[2:arrow_idx] if t.kind == "IDENT")
            rhs = s[toks[arrow_idx].hi :].strip()
            return ParsedTacticStmt("case_branch", label=ctor, names=binders, rhs_str=rhs)

    if head.kind != "IDENT":
        return ParsedTacticStmt("other")

    # `induction x with`
    if head.val == "induction" and len(toks) == 3 and toks[1].kind == "IDENT" and toks[2].val == "with":
        return ParsedTacticStmt("induction_with", label=toks[1].val)

    # `intro x y z`
    if head.val == "intro" and len(toks) >= 2:
        names = tuple(t.val for t in toks[1:] if t.kind == "IDENT")
        if names and len(names) == len(toks) - 1:
            return ParsedTacticStmt("intro", names=names)

    # `by_contra` or `by_contra h`
    if head.val == "by_contra":
        if len(toks) == 1:
            return ParsedTacticStmt("by_contra", label="hcontra")
        if len(toks) == 2 and toks[1].kind == "IDENT":
            return ParsedTacticStmt("by_contra", label=toks[1].val)

    # `by_cases h : P`
    if head.val == "by_cases" and len(toks) >= 4 and toks[1].kind == "IDENT" and toks[2].val == ":":
        prop = s[toks[2].hi :].strip()
        if prop:
            return ParsedTacticStmt("by_cases", label=toks[1].val, type_str=prop)

    # `have [h] : T := by` or `have [h] : T := [by] tac`
    if head.val == "have" and len(toks) >= 4:
        pos = 1
        h_label = ""
        if toks[pos].kind == "IDENT" and pos + 1 < len(toks) and toks[pos + 1].val == ":":
            h_label = toks[pos].val
            pos += 1
        if pos < len(toks) and toks[pos].val == ":":
            colon_tok = toks[pos]
            assign_idx = -1
            depth = 0
            for idx in range(pos + 1, len(toks)):
                tv = toks[idx].val
                if tv in _OPEN_DELIMS:
                    depth += 1
                elif tv in _CLOSE_DELIMS:
                    depth = max(0, depth - 1)
                elif depth == 0 and tv == ":=":
                    assign_idx = idx
                    break
            if assign_idx > pos:
                assign_tok = toks[assign_idx]
                typ_s = s[colon_tok.hi : assign_tok.lo].strip()
                rest_toks = toks[assign_idx + 1 :]
                if len(rest_toks) == 1 and rest_toks[0].kind == "IDENT" and rest_toks[0].val == "by":
                    return ParsedTacticStmt("have_by_head", label=h_label, type_str=typ_s)
                if rest_toks:
                    if rest_toks[0].kind == "IDENT" and rest_toks[0].val == "by" and len(rest_toks) >= 2:
                        rhs_s = s[rest_toks[0].hi :].strip()
                    else:
                        rhs_s = s[assign_tok.hi :].strip()
                    return ParsedTacticStmt("have", label=h_label, type_str=typ_s, rhs_str=rhs_s)

    return ParsedTacticStmt("other")

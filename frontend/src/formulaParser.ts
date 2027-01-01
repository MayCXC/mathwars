/**
 * Rui Ueyama (#day38 / #day43) zero-regex character-stream tokenizer & recursive-descent
 * parser for Fitch row syntax and `MathJSON` expressions on the client.
 */

import type { MathJson } from "./types";

export function isAsciiAlpha(ch: string): boolean {
  if (ch.length !== 1) return false;
  const c = ch.charCodeAt(0);
  return (c >= 65 && c <= 90) || (c >= 97 && c <= 122);
}

export function isAsciiDigit(ch: string): boolean {
  if (ch.length !== 1) return false;
  const c = ch.charCodeAt(0);
  return c >= 48 && c <= 57;
}

export function isAsciiAlnum(ch: string): boolean {
  return isAsciiAlpha(ch) || isAsciiDigit(ch);
}

export function isWhitespaceChar(ch: string): boolean {
  return ch === " " || ch === "\t" || ch === "\n" || ch === "\r";
}

export function isLeanIdentStart(ch: string): boolean {
  return isAsciiAlpha(ch) || ch === "_" || "ℕℤℚℝ⊤⊥".includes(ch);
}

export function isLeanIdentCont(ch: string): boolean {
  return isLeanIdentStart(ch) || isAsciiDigit(ch) || ch === "'";
}

export function isLeanIdent(text: string): boolean {
  const s = text.trim();
  if (!s || !isLeanIdentStart(s[0])) return false;
  for (let i = 1; i < s.length; i++) {
    if (!isLeanIdentCont(s[i])) return false;
  }
  return true;
}

export function sanitizeDomId(text: string, allowHyphen = true, replacement = "_"): string {
  let out = "";
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (isAsciiAlnum(ch) || ch === "_" || (allowHyphen && ch === "-")) {
      out += ch;
    } else if (replacement) {
      out += replacement;
    }
  }
  return out;
}

export function splitWhitespace(text: string): string[] {
  const out: string[] = [];
  let i = 0;
  const n = text.length;
  while (i < n) {
    while (i < n && isWhitespaceChar(text[i])) i++;
    if (i >= n) break;
    const start = i;
    while (i < n && !isWhitespaceChar(text[i])) i++;
    out.push(text.slice(start, i));
  }
  return out;
}

/** Extract trailing balanced `[Rule: tactic]` citation without colliding with `[...]` inside formulas. */
export function splitTrailingCitation(raw: string): { body: string; citation: string | null } {
  const s = raw.trim();
  if (!s.endsWith("]")) return { body: s, citation: null };
  let depth = 0;
  let openPos = -1;
  for (let i = s.length - 1; i >= 0; i--) {
    const ch = s[i];
    if (ch === "]") {
      depth++;
    } else if (ch === "[") {
      depth--;
      if (depth === 0) {
        openPos = i;
        break;
      }
    }
  }
  if (openPos <= 0) {
    return { body: s, citation: null };
  }
  return {
    body: s.slice(0, openPos).trim(),
    citation: s.slice(openPos + 1, -1).trim(),
  };
}

/** Update or append a `[Rule: tactic]` citation on an inline row draft without regexes. */
export function upsertTrailingCitationTactic(raw: string, cleanTac: string): string {
  const { body, citation } = splitTrailingCitation(raw);
  if (citation !== null) {
    const colonIdx = citation.indexOf(":");
    const rulePart = (colonIdx >= 0 ? citation.slice(0, colonIdx) : citation).trim() || "Have";
    return `${body} [${rulePart}: ${cleanTac}]`;
  }
  return `${raw.trim()} [Have: ${cleanTac}]`;
}

/** Split `label := rhs` or `label : rhs` at delimiter depth 0 when `label` is a valid identifier. */
export function splitTopLevelLabel(bodyRaw: string): {
  kind: "let" | "claim" | "none";
  label: string;
  rhs: string;
} {
  let depth = 0;
  const n = bodyRaw.length;
  for (let i = 0; i < n; i++) {
    const ch = bodyRaw[i];
    if ("([{⟨".includes(ch)) {
      depth++;
    } else if (")]}⟩".includes(ch)) {
      depth = Math.max(0, depth - 1);
    } else if (depth === 0) {
      if (bodyRaw.startsWith(":=", i)) {
        const lhs = bodyRaw.slice(0, i).trim();
        if (isLeanIdent(lhs)) {
          return { kind: "let", label: lhs, rhs: bodyRaw.slice(i + 2).trim() };
        }
        break;
      }
      if (ch === ":" && bodyRaw[i + 1] !== "=") {
        const lhs = bodyRaw.slice(0, i).trim();
        if (isLeanIdent(lhs)) {
          return { kind: "claim", label: lhs, rhs: bodyRaw.slice(i + 1).trim() };
        }
        break;
      }
    }
  }
  return { kind: "none", label: "", rhs: bodyRaw };
}

/** Parse `assume [h :] φ` or `hyp [h :] φ` without regular expressions. */
export function tryParseAssumePrefix(trimmed: string): { label: string | null; formula: string } | null {
  const low = trimmed.toLowerCase();
  let rest = "";
  if (low.startsWith("assume") && trimmed.length > 6 && isWhitespaceChar(trimmed[6])) {
    rest = trimmed.slice(6).trim();
  } else if (low.startsWith("hyp") && trimmed.length > 3 && isWhitespaceChar(trimmed[3])) {
    rest = trimmed.slice(3).trim();
  } else {
    return null;
  }
  if (!rest) return null;
  const split = splitTopLevelLabel(rest);
  if (split.kind === "claim") {
    return { label: split.label, formula: split.rhs };
  }
  return { label: null, formula: rest };
}

/** Scan trailing qualified identifier (`MathWars.foo`, `int_sq`, `nat_...`) at end of `text`. */
function trailingIdentSpan(text: string): [number, number] | null {
  const n = text.length;
  let i = n - 1;
  while (i >= 0 && (isLeanIdentCont(text[i]) || text[i] === ".")) {
    i--;
  }
  const start = i + 1;
  if (start >= n || !isLeanIdentStart(text[start])) return null;
  return [start, n];
}

export function extractTrailingSymbolQuery(rawText: string): string {
  const span = trailingIdentSpan(rawText);
  if (!span) return "";
  const token = rawText.slice(span[0], span[1]);
  if (token.startsWith("MathWars.")) return token.slice("MathWars.".length) || "int_";
  if (token.startsWith("int_") || token.startsWith("nat_")) return token;
  return "";
}

export function replaceTrailingSymbolToken(rawText: string, symName: string): string {
  const span = trailingIdentSpan(rawText);
  if (!span) return `${rawText} ${symName}`;
  return `${rawText.slice(0, span[0])}${symName}`;
}

export function containsIdentifierChars(text: string): boolean {
  for (let i = 0; i < text.length; i++) {
    if (isAsciiAlpha(text[i]) || text[i] === "_") return true;
  }
  return false;
}

// --- Client-side Recursive-Descent Formula Parser -> Normative MathJSON (#day43) ---

interface Tok {
  kind: "NUM" | "SYM" | "OP" | "LP" | "RP" | "LA" | "RA" | "COMMA" | "COLON" | "QUANT" | "CMD" | "EOF";
  val: string;
}

const MULTI_OPS: ReadonlyArray<[string, string]> = [
  ["<->", "↔"],
  ["->", "→"],
  ["/\\", "∧"],
  ["\\/", "∨"],
  ["<=", "≤"],
  [">=", "≥"],
  ["!=", "≠"],
  ["==", "="],
  [":=", ":="],
];

const SINGLE_OPS = new Set(["+", "-", "*", "/", "^", "=", "<", ">", "↔", "→", "∧", "∨", "¬", "≤", "≥", "≠", "∣", "∈"]);

const TYPE_SYMBOLS: Record<string, string> = {
  Nat: "NaturalNumbers",
  "ℕ": "NaturalNumbers",
  Int: "Integers",
  "ℤ": "Integers",
  Rat: "Rationals",
  "ℚ": "Rationals",
  Real: "RealNumbers",
  "ℝ": "RealNumbers",
  Prop: "Booleans",
  True: "True",
  "⊤": "True",
  False: "False",
  "⊥": "False",
};

const LATEX_CMD_MAP: Record<string, [Tok["kind"], string]> = {
  leftrightarrow: ["OP", "↔"],
  iff: ["OP", "↔"],
  rightarrow: ["OP", "→"],
  implies: ["OP", "→"],
  to: ["OP", "→"],
  forall: ["QUANT", "∀"],
  exists: ["QUANT", "∃"],
  land: ["OP", "∧"],
  wedge: ["OP", "∧"],
  lor: ["OP", "∨"],
  vee: ["OP", "∨"],
  neg: ["OP", "¬"],
  lnot: ["OP", "¬"],
  leq: ["OP", "≤"],
  le: ["OP", "≤"],
  geq: ["OP", "≥"],
  ge: ["OP", "≥"],
  neq: ["OP", "≠"],
  ne: ["OP", "≠"],
  mid: ["OP", "∣"],
  cdot: ["OP", "*"],
  times: ["OP", "*"],
  in: ["OP", "∈"],
  bot: ["SYM", "False"],
  top: ["SYM", "True"],
};

function tokenizeFormula(src: string): Tok[] {
  const s = src
    .trim()
    .replaceAll("−", "-")
    .replaceAll("×", "*")
    .replaceAll("·", "*")
    .replaceAll("÷", "/");
  const out: Tok[] = [];
  let i = 0;
  const n = s.length;
  while (i < n) {
    const ch = s[i];
    if (isWhitespaceChar(ch)) {
      i++;
      continue;
    }
    let matchedMulti = false;
    for (const [pat, rep] of MULTI_OPS) {
      if (s.startsWith(pat, i)) {
        out.push({ kind: "OP", val: rep });
        i += pat.length;
        matchedMulti = true;
        break;
      }
    }
    if (matchedMulti) continue;
    if (ch === "\\") {
      if (i + 1 < n && !isAsciiAlpha(s[i + 1])) {
        i += 2;
        continue;
      }
      i++;
      const start = i;
      while (i < n && isAsciiAlpha(s[i])) i++;
      const cmd = s.slice(start, i);
      if (cmd === "left" || cmd === "right") continue;
      const mapped = LATEX_CMD_MAP[cmd];
      if (mapped) {
        out.push({ kind: mapped[0], val: mapped[1] });
        continue;
      }
      if (cmd === "frac" || cmd === "sqrt" || cmd === "mathbb" || cmd === "mathrm" || cmd === "text") {
        out.push({ kind: "CMD", val: cmd });
        continue;
      }
      out.push({ kind: "SYM", val: cmd });
      continue;
    }
    if ("([{".includes(ch)) {
      out.push({ kind: "LP", val: ch });
      i++;
      continue;
    }
    if (")]}".includes(ch)) {
      out.push({ kind: "RP", val: ch });
      i++;
      continue;
    }
    if (ch === "⟨") {
      out.push({ kind: "LA", val: ch });
      i++;
      continue;
    }
    if (ch === "⟩") {
      out.push({ kind: "RA", val: ch });
      i++;
      continue;
    }
    if (ch === ",") {
      out.push({ kind: "COMMA", val: ch });
      i++;
      continue;
    }
    if (ch === ":") {
      out.push({ kind: "COLON", val: ":" });
      i++;
      continue;
    }
    if (ch === "∀" || ch === "∃") {
      out.push({ kind: "QUANT", val: ch });
      i++;
      continue;
    }
    if (ch === "~") {
      out.push({ kind: "OP", val: "¬" });
      i++;
      continue;
    }
    if (SINGLE_OPS.has(ch)) {
      out.push({ kind: "OP", val: ch });
      i++;
      continue;
    }
    if (isAsciiDigit(ch)) {
      const start = i;
      while (i < n && (isAsciiDigit(s[i]) || (s[i] === "." && i + 1 < n && isAsciiDigit(s[i + 1])))) {
        i++;
      }
      out.push({ kind: "NUM", val: s.slice(start, i) });
      continue;
    }
    if (isLeanIdentStart(ch)) {
      const start = i;
      i++;
      while (i < n && (isLeanIdentCont(s[i]) || s[i] === ".")) i++;
      const word = s.slice(start, i);
      if (word === "forall") out.push({ kind: "QUANT", val: "∀" });
      else if (word === "exists") out.push({ kind: "QUANT", val: "∃" });
      else if (word === "not") out.push({ kind: "OP", val: "¬" });
      else if (word === "and") out.push({ kind: "OP", val: "∧" });
      else if (word === "or") out.push({ kind: "OP", val: "∨" });
      else out.push({ kind: "SYM", val: word });
      continue;
    }
    out.push({ kind: "SYM", val: ch });
    i++;
  }
  out.push({ kind: "EOF", val: "" });
  return out;
}

export function parseFormulaToMathJson(text: string): MathJson {
  const toks = tokenizeFormula(text);
  let pos = 0;
  const peek = (): Tok => toks[Math.min(toks.length - 1, pos)];
  const consume = (): Tok => {
    const t = toks[pos];
    if (pos < toks.length - 1) pos++;
    return t;
  };

  const tryParenBinder = (): MathJson[] | null => {
    const save = pos;
    if (consume().kind !== "LP") {
      pos = save;
      return null;
    }
    const names: string[] = [];
    while (peek().kind === "SYM") names.push(consume().val);
    if (names.length === 0 || peek().kind !== "COLON") {
      pos = save;
      return null;
    }
    consume();
    const dom = parseIff();
    if (peek().kind !== "RP") {
      pos = save;
      return null;
    }
    consume();
    return names.map((nm) => ["Element", nm, dom]);
  };

  const parseQuantifier = (): MathJson => {
    const q = consume().val === "∀" ? "ForAll" : "Exists";
    const binders: MathJson[] = [];
    while (peek().kind === "SYM" || peek().kind === "LP") {
      if (peek().kind === "LP") {
        const pb = tryParenBinder();
        if (pb) {
          binders.push(...pb);
          continue;
        }
        break;
      }
      const names: string[] = [];
      while (peek().kind === "SYM") names.push(consume().val);
      if (peek().kind === "COLON") {
        consume();
        const dom = parseAdd();
        for (const nm of names) binders.push(["Element", nm, dom]);
      } else {
        binders.push(...names);
      }
      if (peek().kind === "COMMA") break;
    }
    if (peek().kind === "COMMA") consume();
    const body = parseIff();
    const bNode: MathJson = binders.length === 1 ? binders[0] : ["Tuple", ...binders];
    return [q, bNode, body];
  };

  const parseIff = (): MathJson => {
    if (peek().kind === "QUANT") return parseQuantifier();
    let lhs = parseImplies();
    while (peek().kind === "OP" && peek().val === "↔") {
      consume();
      lhs = ["Equivalent", lhs, parseImplies()];
    }
    return lhs;
  };

  const parseImplies = (): MathJson => {
    const lhs = parseOr();
    if (peek().kind === "OP" && peek().val === "→") {
      consume();
      return ["Implies", lhs, parseImplies()];
    }
    return lhs;
  };

  const parseOr = (): MathJson => {
    const items: MathJson[] = [parseAnd()];
    while (peek().kind === "OP" && peek().val === "∨") {
      consume();
      items.push(parseAnd());
    }
    return items.length === 1 ? items[0] : ["Or", ...items];
  };

  const parseAnd = (): MathJson => {
    const items: MathJson[] = [parseNot()];
    while (peek().kind === "OP" && peek().val === "∧") {
      consume();
      items.push(parseNot());
    }
    return items.length === 1 ? items[0] : ["And", ...items];
  };

  const parseNot = (): MathJson => {
    if (peek().kind === "OP" && peek().val === "¬") {
      consume();
      return ["Not", parseNot()];
    }
    return parseRelation();
  };

  const parseRelation = (): MathJson => {
    const lhs = parseAdd();
    const relMap: Record<string, string> = {
      "=": "Equal",
      ":=": "Assign",
      "≠": "NotEqual",
      "<": "Less",
      "≤": "LessEqual",
      ">": "Greater",
      "≥": "GreaterEqual",
      "∣": "Divides",
      "∈": "Element",
    };
    if (peek().kind === "COLON") {
      consume();
      return ["HasType", lhs, parseIff()];
    }
    if (peek().kind === "OP" && peek().val in relMap) {
      const op = consume().val;
      return [relMap[op], lhs, parseAdd()];
    }
    return lhs;
  };

  const parseAdd = (): MathJson => {
    let lhs = parseMul();
    while (peek().kind === "OP" && (peek().val === "+" || peek().val === "-")) {
      const op = consume().val;
      const rhs = parseMul();
      if (op === "+") {
        lhs = Array.isArray(lhs) && lhs[0] === "Add" ? ["Add", ...lhs.slice(1), rhs] : ["Add", lhs, rhs];
      } else {
        lhs = ["Subtract", lhs, rhs];
      }
    }
    return lhs;
  };

  const parseMul = (): MathJson => {
    let lhs = parseUnary();
    while (true) {
      const t = peek();
      if (t.kind === "OP" && (t.val === "*" || t.val === "/")) {
        consume();
        const rhs = parseUnary();
        if (t.val === "*") {
          lhs =
            Array.isArray(lhs) && lhs[0] === "Multiply"
              ? ["Multiply", ...lhs.slice(1), rhs]
              : ["Multiply", lhs, rhs];
        } else {
          lhs = ["Divide", lhs, rhs];
        }
        continue;
      }
      if (typeof lhs === "number" && (t.kind === "SYM" || t.kind === "LP" || t.kind === "CMD")) {
        const rhs = parsePower();
        lhs = ["Multiply", lhs, rhs];
        continue;
      }
      if (
        Array.isArray(lhs) &&
        (t.kind === "LP" ||
          ((t.kind === "SYM" || t.kind === "CMD") &&
            ["Multiply", "Power", "Add", "Subtract", "Divide", "Sqrt"].includes(String(lhs[0]))))
      ) {
        const rhs = parsePower();
        lhs = lhs[0] === "Multiply" ? ["Multiply", ...lhs.slice(1), rhs] : ["Multiply", lhs, rhs];
        continue;
      }
      break;
    }
    return lhs;
  };

  const parseUnary = (): MathJson => {
    if (peek().kind === "OP" && peek().val === "-") {
      consume();
      const inner = parseUnary();
      return typeof inner === "number" ? -inner : ["Negate", inner];
    }
    if (peek().kind === "OP" && peek().val === "+") {
      consume();
      return parseUnary();
    }
    return parseApplication();
  };

  const parseApplication = (): MathJson => {
    const base = parsePower();
    if (
      typeof base === "string" &&
      !["True", "False", "Integers", "NaturalNumbers", "Rationals", "RealNumbers", "Booleans"].includes(base)
    ) {
      if (peek().kind === "LP") {
        consume();
        const args: MathJson[] = [];
        if (peek().kind !== "RP") {
          args.push(parseIff());
          while (peek().kind === "COMMA") {
            consume();
            args.push(parseIff());
          }
        }
        if (peek().kind === "RP") consume();
        return [base === "sqrt" ? "Sqrt" : base, ...args];
      }
      const curried: MathJson[] = [];
      while (
        (peek().kind === "SYM" || peek().kind === "NUM" || peek().kind === "LP") &&
        (base.includes(".") || base.length > 1)
      ) {
        if (peek().kind === "LP") {
          consume();
          const a = parseIff();
          if (peek().kind === "RP") consume();
          curried.push(a);
        } else {
          curried.push(parseAtom());
        }
      }
      if (curried.length > 0) return [base, ...curried];
    }
    return base;
  };

  const parsePower = (): MathJson => {
    const base = parseAtom();
    if (peek().kind === "OP" && peek().val === "^") {
      consume();
      return ["Power", base, parseUnary()];
    }
    return base;
  };

  const parseAtom = (): MathJson => {
    const tok = peek();
    if (tok.kind === "CMD") {
      consume();
      if (tok.val === "frac") return ["Divide", parseAtom(), parseAtom()];
      if (tok.val === "sqrt") return ["Sqrt", parseAtom()];
      if (tok.val === "mathbb") {
        const inner = String(parseAtom());
        const bb: Record<string, string> = {
          N: "NaturalNumbers",
          Z: "Integers",
          Q: "Rationals",
          R: "RealNumbers",
        };
        return bb[inner] ?? inner;
      }
      return parseAtom();
    }
    if (tok.kind === "NUM") {
      consume();
      return Number(tok.val);
    }
    if (tok.kind === "SYM") {
      consume();
      return TYPE_SYMBOLS[tok.val] ?? tok.val;
    }
    if (tok.kind === "LP") {
      consume();
      const inner = parseIff();
      if (peek().kind === "RP") consume();
      return inner;
    }
    if (tok.kind === "LA") {
      consume();
      const items: MathJson[] = [];
      if (peek().kind !== "RA") {
        items.push(parseIff());
        while (peek().kind === "COMMA") {
          consume();
          items.push(parseIff());
        }
      }
      if (peek().kind === "RA") consume();
      return ["Tuple", ...items];
    }
    if (tok.kind === "QUANT") return parseQuantifier();
    consume();
    return tok.val || "Nothing";
  };

  if (peek().kind === "EOF") return "Nothing";
  return parseIff();
}

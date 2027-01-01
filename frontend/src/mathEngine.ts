import { containsIdentifierChars, sanitizeDomId } from "./formulaParser";
import type { MathJson, SheetCell, TheoryRule } from "./types";

export function unwrapMathJson(node: MathJson): MathJson {
  if (node !== null && typeof node === "object" && !Array.isArray(node)) {
    if (Array.isArray(node.fn)) return node.fn;
    if (typeof node.sym === "string") return node.sym;
    if (typeof node.num === "string") {
      const n = Number(node.num);
      return Number.isSafeInteger(n) ? n : node.num;
    }
    if (typeof node.str === "string") return node.str;
  }
  return node;
}

export function getExplicitMathJsonId(node: MathJson): string | null {
  if (node !== null && typeof node === "object" && !Array.isArray(node) && typeof node.id === "string") {
    return node.id;
  }
  return null;
}

export function withMathJsonId(node: MathJson, id: string): MathJson {
  const u = unwrapMathJson(node);
  if (typeof u === "number") return { num: String(u), id };
  if (typeof u === "string") return { sym: u, id };
  if (Array.isArray(u)) return { fn: u, id };
  return node;
}

/** Stamp deterministic intrinsic node IDs onto every AST node in a cell (matching `Expr.id` in `graspable-math.tsx`) so subterms keep unique identity across structural rewrites without path collisions. */
export function stampCellIntrinsicIds(cell: SheetCell): SheetCell {
  const safeCell = sanitizeDomId(cell.id, true, "_");
  let seq = 0;
  const stamp = (node: MathJson): MathJson => {
    const existing = getExplicitMathJsonId(node);
    const id = existing ?? `mj-${safeCell}-${seq++}`;
    const u = unwrapMathJson(node);
    if (u === "Nothing") return "Nothing";
    if (typeof u === "number") return { num: String(u), id };
    if (typeof u === "string") return { sym: u, id };
    if (Array.isArray(u) && u.length > 0) {
      const head = unwrapMathJson(u[0]);
      const stampedArgs = u.slice(1).map(stamp);
      return { fn: [head, ...stampedArgs], id };
    }
    return node;
  };
  return {
    ...cell,
    math_json: stamp(cell.math_json),
  };
}

let _freshCounter = 0;
function freshWrap(node: MathJson, tag: string): MathJson {
  _freshCounter = (_freshCounter + 1) % 1_000_000;
  return withMathJsonId(node, `mj-new-${tag}-${_freshCounter}`);
}

/** Strip transient client `{ fn/sym/num, id }` wrappers back to clean canonical MathJSON before sending to server. */
export function stripIntrinsicIds(node: MathJson): MathJson {
  const u = unwrapMathJson(node);
  if (Array.isArray(u)) {
    return u.map(stripIntrinsicIds);
  }
  return u;
}

export function mathJsonEquals(a: MathJson, b: MathJson): boolean {
  const ua = unwrapMathJson(a);
  const ub = unwrapMathJson(b);
  if (typeof ua !== typeof ub) return false;
  if (Array.isArray(ua) && Array.isArray(ub)) {
    if (ua.length !== ub.length) return false;
    return ua.every((item, i) => mathJsonEquals(item, ub[i]));
  }
  return ua === ub;
}

const PREC: Record<string, number> = {
  ForAll: 10,
  Exists: 10,
  Equivalent: 15,
  Implies: 20,
  Or: 30,
  And: 35,
  Equal: 40,
  NotEqual: 40,
  Less: 40,
  LessEqual: 40,
  Greater: 40,
  GreaterEqual: 40,
  Divides: 40,
  Element: 40,
  HasType: 12,
  Add: 50,
  Subtract: 50,
  Multiply: 60,
  Divide: 60,
  Rational: 60,
  Negate: 70,
  Not: 75,
  Power: 80,
};

const INFIX_LEAN: Record<string, string> = {
  Add: "+",
  Subtract: "-",
  Multiply: "*",
  Divide: "/",
  Rational: "/",
  Equal: "=",
  NotEqual: "≠",
  Less: "<",
  LessEqual: "≤",
  Greater: ">",
  GreaterEqual: "≥",
  Divides: "∣",
  Element: "∈",
  HasType: ":",
  And: "∧",
  Or: "∨",
  Implies: "→",
  Equivalent: "↔",
};

const TYPE_LEAN: Record<string, string> = {
  NaturalNumbers: "Nat",
  Integers: "Int",
  Rationals: "Rat",
  RealNumbers: "Real",
  Booleans: "Prop",
  True: "True",
  False: "False",
};

export function mathJsonToFormula(node: MathJson, parentPrec = 0): string {
  const u = unwrapMathJson(node);
  if (typeof u === "number") return u < 0 && parentPrec > 50 ? `(${u})` : String(u);
  if (typeof u === "string") return TYPE_LEAN[u] ?? u;
  if (!Array.isArray(u) || u.length === 0) return "";

  const head = String(unwrapMathJson(u[0]));
  const args = u.slice(1);
  const myPrec = PREC[head] ?? 90;

  if (head === "Negate" && args.length === 1) {
    const inner = mathJsonToFormula(args[0], 70);
    const out = `-${inner}`;
    return parentPrec > 70 ? `(${out})` : out;
  }
  if (head === "Not" && args.length === 1) {
    const a0 = unwrapMathJson(args[0]);
    const needsP = Array.isArray(a0) && (PREC[String(unwrapMathJson(a0[0]))] ?? 90) < 75;
    const inner = mathJsonToFormula(args[0], 75);
    return `¬${needsP ? `(${inner})` : inner}`;
  }
  if (head === "Power" && args.length === 2) {
    const expU = unwrapMathJson(args[1]);
    if (expU === 2) {
      const base = mathJsonToFormula(args[0], 65);
      const out = `${base} * ${base}`;
      return parentPrec > 60 ? `(${out})` : out;
    }
    const base = mathJsonToFormula(args[0], 80);
    const exp = mathJsonToFormula(args[1], 80);
    return `${base} ^ ${exp}`;
  }
  if ((head === "ForAll" || head === "Exists") && args.length === 2) {
    const q = head === "ForAll" ? "∀" : "∃";
    const b = unwrapMathJson(args[0]);
    let binderStr = mathJsonToFormula(args[0]);
    if (Array.isArray(b)) {
      const bHead = String(unwrapMathJson(b[0]));
      if (bHead === "Element" && b.length === 3) {
        binderStr = `${mathJsonToFormula(b[1])} : ${mathJsonToFormula(b[2])}`;
      } else if (bHead === "Tuple") {
        binderStr = b
          .slice(1)
          .map((item) => {
            const iu = unwrapMathJson(item);
            if (Array.isArray(iu) && unwrapMathJson(iu[0]) === "Element" && iu.length === 3) {
              return `(${mathJsonToFormula(iu[1])} : ${mathJsonToFormula(iu[2])})`;
            }
            return mathJsonToFormula(item);
          })
          .join(" ");
      }
    }
    const body = mathJsonToFormula(args[1], 0);
    const out = `${q} ${binderStr}, ${body}`;
    return parentPrec > 10 ? `(${out})` : out;
  }
  if (head in INFIX_LEAN && args.length >= 2) {
    const op = INFIX_LEAN[head];
    const parts = args.map((arg, i) => {
      const childNeed =
        head === "Implies"
          ? i === 0
            ? myPrec + 1
            : myPrec
          : head === "Subtract" && i > 0
            ? myPrec + 1
            : myPrec;
      return mathJsonToFormula(arg, childNeed);
    });
    const joined = parts.join(` ${op} `);
    return myPrec < parentPrec ? `(${joined})` : joined;
  }
  return `${head} ${args.map((a) => mathJsonToFormula(a, 95)).join(" ")}`.trim();
}

function sumToInt(n: number): number {
  const k = Math.max(0, Math.floor(n));
  return (k * (k + 1)) / 2;
}

function sumOddsInt(n: number): number {
  const k = Math.max(0, Math.floor(n));
  return k * k;
}

export function evalMathJsonReal(
  node: MathJson,
  env: Record<string, number | boolean>,
): number | boolean | null {
  const u = unwrapMathJson(node);
  if (typeof u === "number") return u;
  if (typeof u === "string") {
    if (u === "True") return true;
    if (u === "False") return false;
    if (u === "Pi") return Math.PI;
    if (u === "ExponentialE") return Math.E;
    if (u in env) return env[u];
    return null;
  }
  if (!Array.isArray(u) || u.length === 0) return null;

  const head = String(unwrapMathJson(u[0]));
  const args = u.slice(1);

  if (head === "MathWars.sumTo" && args.length === 1) {
    const v = evalMathJsonReal(args[0], env);
    return typeof v === "number" ? sumToInt(v) : null;
  }
  if (head === "MathWars.sumOdds" && args.length === 1) {
    const v = evalMathJsonReal(args[0], env);
    return typeof v === "number" ? sumOddsInt(v) : null;
  }
  if (head === "MathWars.eulerPoly" && args.length === 1) {
    const v = evalMathJsonReal(args[0], env);
    return typeof v === "number" ? v * v + v + 41 : null;
  }

  if (head === "HasType" && args.length === 2) {
    return evalMathJsonReal(args[0], env);
  }
  if (head === "Negate" && args.length === 1) {
    const v = evalMathJsonReal(args[0], env);
    return typeof v === "number" ? -v : null;
  }
  if (head === "Sqrt" && args.length === 1) {
    const v = evalMathJsonReal(args[0], env);
    return typeof v === "number" && v >= 0 ? Math.sqrt(v) : null;
  }
  if (head === "Add") {
    let acc = 0;
    for (const a of args) {
      const v = evalMathJsonReal(a, env);
      if (typeof v !== "number") return null;
      acc += v;
    }
    return acc;
  }
  if (head === "Subtract" && args.length === 2) {
    const l = evalMathJsonReal(args[0], env);
    const r = evalMathJsonReal(args[1], env);
    return typeof l === "number" && typeof r === "number" ? l - r : null;
  }
  if (head === "Multiply") {
    let acc = 1;
    for (const a of args) {
      const v = evalMathJsonReal(a, env);
      if (typeof v !== "number") return null;
      acc *= v;
    }
    return acc;
  }
  if ((head === "Divide" || head === "Rational") && args.length === 2) {
    const l = evalMathJsonReal(args[0], env);
    const r = evalMathJsonReal(args[1], env);
    if (typeof l !== "number" || typeof r !== "number" || Math.abs(r) < 1e-12) return null;
    return l / r;
  }
  if (head === "Power" && args.length === 2) {
    const l = evalMathJsonReal(args[0], env);
    const r = evalMathJsonReal(args[1], env);
    return typeof l === "number" && typeof r === "number" ? Math.pow(l, r) : null;
  }
  if (
    (head === "Equal" ||
      head === "NotEqual" ||
      head === "Less" ||
      head === "LessEqual" ||
      head === "Greater" ||
      head === "GreaterEqual" ||
      head === "Divides") &&
    args.length === 2
  ) {
    const l = evalMathJsonReal(args[0], env);
    const r = evalMathJsonReal(args[1], env);
    if (typeof l !== "number" || typeof r !== "number") return null;
    switch (head) {
      case "Equal":
        return Math.abs(l - r) < 1e-9;
      case "NotEqual":
        return Math.abs(l - r) >= 1e-9;
      case "Less":
        return l < r - 1e-9;
      case "LessEqual":
        return l <= r + 1e-9;
      case "Greater":
        return l > r + 1e-9;
      case "GreaterEqual":
        return l >= r - 1e-9;
      case "Divides": {
        const li = Math.round(l);
        const ri = Math.round(r);
        return li !== 0 && ri % li === 0;
      }
    }
  }
  if (head === "Not" && args.length === 1) {
    const v = evalMathJsonReal(args[0], env);
    return typeof v === "boolean" ? !v : null;
  }
  if (head === "And") {
    for (const a of args) {
      const v = evalMathJsonReal(a, env);
      if (typeof v !== "boolean") return null;
      if (!v) return false;
    }
    return true;
  }
  if (head === "Or") {
    for (const a of args) {
      const v = evalMathJsonReal(a, env);
      if (typeof v !== "boolean") return null;
      if (v) return true;
    }
    return false;
  }
  if (head === "Implies" && args.length === 2) {
    const l = evalMathJsonReal(args[0], env);
    const r = evalMathJsonReal(args[1], env);
    return typeof l === "boolean" && typeof r === "boolean" ? !l || r : null;
  }
  if (head === "Equivalent" && args.length === 2) {
    const l = evalMathJsonReal(args[0], env);
    const r = evalMathJsonReal(args[1], env);
    return typeof l === "boolean" && typeof r === "boolean" ? l === r : null;
  }
  return null;
}

/** Return relational evaluation `{ holds, lhs, rhs, op }` for 2D quadtree shading & witness readouts. */
export function evalRelationMargin(
  node: MathJson,
  env: Record<string, number | boolean>,
): { holds: boolean; lhs: number; rhs: number; op: string } | null {
  const u = unwrapMathJson(node);
  if (!Array.isArray(u)) return null;
  const head = String(unwrapMathJson(u[0]));
  if (head === "Not" && u.length === 2) {
    const inner = unwrapMathJson(u[1]);
    if (Array.isArray(inner) && unwrapMathJson(inner[0]) === "ForAll" && inner.length === 3) {
      return evalRelationMargin(inner[2], env);
    }
  }
  if (head === "ForAll" && u.length === 3) {
    return evalRelationMargin(u[2], env);
  }
  if (u.length !== 3) return null;
  const l = evalMathJsonReal(u[1], env);
  const r = evalMathJsonReal(u[2], env);
  if (typeof l !== "number" || typeof r !== "number") return null;
  switch (head) {
    case "LessEqual":
      return { holds: l <= r + 1e-9, lhs: l, rhs: r, op: "≤" };
    case "Less":
      return { holds: l < r - 1e-9, lhs: l, rhs: r, op: "<" };
    case "GreaterEqual":
      return { holds: l >= r - 1e-9, lhs: l, rhs: r, op: "≥" };
    case "Greater":
      return { holds: l > r + 1e-9, lhs: l, rhs: r, op: ">" };
    case "Equal":
      return { holds: Math.abs(l - r) < 1e-7, lhs: l, rhs: r, op: "=" };
    case "Divides": {
      const li = Math.round(l);
      const ri = Math.round(r);
      return { holds: li !== 0 && ri % li === 0, lhs: li, rhs: ri, op: "∣" };
    }
    default:
      return null;
  }
}

// --- Fitch Scope Visibility & Subformula Polarity ---

export type Polarity = "pos" | "neg";

export interface SubformulaOccurrence {
  nodeId: string;
  cellId: string;
  cellIdx: number;
  path: number[];
  rawNode: MathJson;
  mathJson: MathJson;
  polarity: Polarity;
}

export function isCellOpenHole(c: SheetCell): boolean {
  if (c.role !== "goal" && c.role !== "claim" && c.role !== "calc") return false;
  const r = (c.rule || "").trim().toLowerCase();
  const t = (c.tactic || "").trim().toLowerCase();
  return r === "?" || r === "hole" || r === "open" || r === "sorry" || t === "sorry" || t === "?";
}

/** Fitch 1952 subordinate bar visibility: prior row `i < targetIdx` is visible iff `min_{i..targetIdx} depth >= depth[i]` and no new sibling bar opened at `1 <= d <= depth[i]`. */
export function isFitchVisible(cells: SheetCell[], fromIdx: number, atIdx: number): boolean {
  if (fromIdx >= atIdx) return false;
  const reqDepth = cells[fromIdx].depth;
  for (let k = fromIdx; k <= atIdx; k++) {
    if (cells[k].depth < reqDepth) return false;
  }
  if (reqDepth === 0) return true;
  for (let m = fromIdx + 1; m <= atIdx; m++) {
    const dm = cells[m].depth;
    if (dm >= 1 && dm <= reqDepth && cells[m].role === "hypothesis") {
      let sawBody = false;
      for (let b = fromIdx; b < m; b++) {
        if (cells[b].depth >= dm && cells[b].role !== "domain" && cells[b].role !== "hypothesis") {
          sawBody = true;
          break;
        }
      }
      if (sawBody) return false;
    }
  }
  return true;
}

/** Dragology-compliant hyphenated SVG layer ID (no slashes, colons, or dots per Dragology AGENTS.md). */
export function makeNodeId(cellId: string, path: number[], rawNode?: MathJson): string {
  const explicit = rawNode !== undefined ? getExplicitMathJsonId(rawNode) : null;
  if (explicit) return explicit;
  const safeCell = sanitizeDomId(cellId, true, "_");
  return path.length === 0 ? `node-${safeCell}-root` : `node-${safeCell}-${path.join("-")}`;
}

export function collectOccurrences(
  cell: SheetCell,
  cellIdx: number,
  rootPolarity: Polarity,
): SubformulaOccurrence[] {
  const out: SubformulaOccurrence[] = [];
  const walk = (rawNode: MathJson, path: number[], pol: Polarity) => {
    const u = unwrapMathJson(rawNode);
    if (u === "Nothing") return;
    out.push({
      nodeId: makeNodeId(cell.id, path, rawNode),
      cellId: cell.id,
      cellIdx,
      path,
      rawNode,
      mathJson: u,
      polarity: pol,
    });
    if (Array.isArray(u) && u.length > 1) {
      const head = String(unwrapMathJson(u[0]));
      for (let i = 1; i < u.length; i++) {
        let childPol = pol;
        if (head === "Implies" && i === 1) childPol = pol === "pos" ? "neg" : "pos";
        else if (head === "Not") childPol = pol === "pos" ? "neg" : "pos";
        walk(u[i], [...path, i], childPol);
      }
    }
  };
  walk(cell.math_json, [], rootPolarity);
  return out;
}

export function replaceAtPath(root: MathJson, path: number[], replacement: MathJson): MathJson {
  if (path.length === 0) return replacement;
  const rootId = getExplicitMathJsonId(root);
  const u = unwrapMathJson(root);
  if (!Array.isArray(u)) return root;
  const [headIdx, ...rest] = path;
  const nextArr = u.map((item, idx) =>
    idx === headIdx ? replaceAtPath(item, rest, replacement) : item,
  );
  return rootId ? withMathJsonId(nextArr, rootId) : nextArr;
}

function deterministicCellId(prefix: string, cells: SheetCell[], tag: string): string {
  const clean = sanitizeDomId(tag, false, "");
  return `${prefix}${cells.length}_${clean}`;
}

function nextStepLabel(cells: SheetCell[], suffix = ""): string {
  const used = new Set(cells.map((c) => c.label).filter(Boolean));
  let n = cells.filter((c) => c.role !== "domain").length;
  while (used.has(`h${n}${suffix}`)) n += 1;
  return `h${n}${suffix}`;
}

export function makeSyntheticCell(partial: {
  id: string;
  depth: number;
  role: SheetCell["role"];
  label?: string;
  mathJson: MathJson;
  formula?: string;
  rule: string;
  refs?: string[];
  tactic?: string;
  plotted?: boolean;
  lattice?: SheetCell["lattice"];
  emergeFromId?: string;
}): SheetCell {
  const formula = partial.formula ?? mathJsonToFormula(partial.mathJson);
  const isHole = partial.rule === "?";
  const provedBit =
    partial.lattice === "proved" ||
    partial.lattice === "contradiction" ||
    partial.role === "hypothesis" ||
    partial.role === "let";
  const refutedBit =
    partial.lattice === "refuted" || partial.lattice === "contradiction";
  const lat: SheetCell["lattice"] =
    provedBit && refutedBit
      ? "contradiction"
      : provedBit
        ? "proved"
        : refutedBit
          ? "refuted"
          : "indeterminate";
  const built: SheetCell = {
    id: partial.id,
    depth: partial.depth,
    role: partial.role,
    label: partial.label ?? "",
    formula,
    math_json: stripIntrinsicIds(partial.mathJson),
    latex: "",
    rule: partial.rule,
    refs: partial.refs ?? [],
    tactic: partial.tactic ?? "",
    plotted: partial.plotted ?? false,
    plot_color: "",
    domain: null,
    hole_kind: isHole ? "empty_hole" : "filled",
    lattice: lat,
    lattice_label:
      lat === "proved"
        ? "Proved"
        : lat === "refuted"
          ? "Refuted"
          : lat === "contradiction"
            ? "Contradiction (⊥)"
            : "Indeterminate",
    proved_bit: provedBit,
    refuted_bit: refutedBit,
    witness: null,
    counterexample: null,
    vacuous_hypotheses: false,
    scope_error: "",
    diagnostic: "",
    reflection_note: "",
    emergeFromId: partial.emergeFromId,
  };
  return stampCellIntrinsicIds(built);
}

// --- 1. Root Connective Actions (`→I`, `¬I`, `∧I` on Open Holes; `∧E`, `∀E` at Witness on Hypotheses) ---

export function computeRootConnectiveAction(
  cells: SheetCell[],
  cellIdx: number,
  probedWitness?: { x: number; y: number },
): { title: string; nextCells: SheetCell[] } | null {
  const cell = cells[cellIdx];
  if (!cell) return null;
  const u = unwrapMathJson(cell.math_json);

  if (isCellOpenHole(cell) && Array.isArray(u)) {
    const head = String(unwrapMathJson(u[0]));
    if (head === "Implies" && u.length === 3) {
      const subDepth = cell.depth + 1;
      const hId = deterministicCellId("h", cells, `${cell.id}_imp`);
      const gId = deterministicCellId("g", cells, `${cell.id}_goal`);
      const hLabel = nextStepLabel(cells);
      const hyp = makeSyntheticCell({
        id: hId,
        depth: subDepth,
        role: "hypothesis",
        label: hLabel,
        mathJson: u[1],
        rule: "Hypothesis",
        plotted: true,
        lattice: "proved",
        emergeFromId: `row-${cell.id}`,
      });
      const subGoal = makeSyntheticCell({
        id: gId,
        depth: subDepth,
        role: "goal",
        mathJson: u[2],
        rule: "?",
        tactic: "sorry",
        plotted: cell.plotted,
        emergeFromId: `row-${cell.id}`,
      });
      return {
        title: "→I (open subordinate Fitch bar)",
        nextCells: [...cells.slice(0, cellIdx), hyp, subGoal, ...cells.slice(cellIdx + 1)],
      };
    }
    if (head === "Not" && u.length === 2) {
      const subDepth = cell.depth + 1;
      const hId = deterministicCellId("h", cells, `${cell.id}_not`);
      const gId = deterministicCellId("g", cells, `${cell.id}_bot`);
      const hLabel = nextStepLabel(cells);
      const hyp = makeSyntheticCell({
        id: hId,
        depth: subDepth,
        role: "hypothesis",
        label: hLabel,
        mathJson: u[1],
        rule: "Hypothesis",
        plotted: true,
        lattice: "proved",
        emergeFromId: `row-${cell.id}`,
      });
      const subGoal = makeSyntheticCell({
        id: gId,
        depth: subDepth,
        role: "goal",
        mathJson: "False",
        formula: "False",
        rule: "?",
        tactic: "sorry",
        emergeFromId: `row-${cell.id}`,
      });
      return {
        title: "¬I (assume toward ⊥)",
        nextCells: [...cells.slice(0, cellIdx), hyp, subGoal, ...cells.slice(cellIdx + 1)],
      };
    }
    if (head === "And" && u.length === 3) {
      const g1 = makeSyntheticCell({
        id: deterministicCellId("g", cells, `${cell.id}_a`),
        depth: cell.depth,
        role: "claim",
        label: nextStepLabel(cells, "a"),
        mathJson: u[1],
        rule: "?",
        tactic: "sorry",
        emergeFromId: `row-${cell.id}`,
      });
      const g2 = makeSyntheticCell({
        id: deterministicCellId("g", cells, `${cell.id}_b`),
        depth: cell.depth,
        role: "claim",
        label: nextStepLabel(cells, "b"),
        mathJson: u[2],
        rule: "?",
        tactic: "sorry",
        emergeFromId: `row-${cell.id}`,
      });
      const joinGoal = makeSyntheticCell({
        id: cell.id,
        depth: cell.depth,
        role: "goal",
        mathJson: u,
        rule: "∧I",
        refs: [g1.label, g2.label],
        tactic: `exact ⟨${g1.label}, ${g2.label}⟩`,
      });
      return {
        title: "∧I (split conjunction)",
        nextCells: [...cells.slice(0, cellIdx), g1, g2, joinGoal, ...cells.slice(cellIdx + 1)],
      };
    }
    if (head === "Or" && u.length === 3) {
      const leftLabel = nextStepLabel(cells);
      const leftGoal = makeSyntheticCell({
        id: deterministicCellId("g", cells, `${cell.id}_orl`),
        depth: cell.depth,
        role: "claim",
        label: leftLabel,
        mathJson: u[1],
        rule: "?",
        tactic: "sorry",
        emergeFromId: `row-${cell.id}`,
      });
      const closedOr: SheetCell = {
        ...cell,
        rule: "∨I1",
        refs: [leftLabel],
        tactic: `exact Or.inl ${leftLabel}`,
      };
      return {
        title: "∨I1 (prove left disjunct)",
        nextCells: [...cells.slice(0, cellIdx), leftGoal, closedOr, ...cells.slice(cellIdx + 1)],
      };
    }
  }

  // Disjunction elimination `h : A ∨ B` (`∨E` -> two sibling Fitch case bars `| hl : A ... ⊢ G` and `| hr : B ... ⊢ G`)
  if (
    !isCellOpenHole(cell) &&
    cell.role !== "domain" &&
    Array.isArray(u) &&
    unwrapMathJson(u[0]) === "Or" &&
    u.length === 3
  ) {
    const goalIdx = cells.findIndex(
      (c, gi) => gi > cellIdx && isCellOpenHole(c) && c.depth === cell.depth,
    );
    if (goalIdx >= 0) {
      const gCell = cells[goalIdx];
      const ref = cell.label || cell.id;
      const subDepth = gCell.depth + 1;
      const hlLabel = nextStepLabel(cells, "l");
      const hrLabel = nextStepLabel(cells, "r");
      const case1Hyp = makeSyntheticCell({
        id: deterministicCellId("h", cells, `${cell.id}_cl`),
        depth: subDepth,
        role: "hypothesis",
        label: hlLabel,
        mathJson: u[1],
        rule: "CaseLeft",
        refs: [ref],
        plotted: true,
        lattice: "proved",
        emergeFromId: `row-${cell.id}`,
      });
      const case1Goal = makeSyntheticCell({
        id: deterministicCellId("g", cells, `${gCell.id}_cl`),
        depth: subDepth,
        role: "goal",
        mathJson: gCell.math_json,
        formula: gCell.formula,
        rule: "?",
        tactic: "sorry",
        emergeFromId: `row-${gCell.id}`,
      });
      const case2Hyp = makeSyntheticCell({
        id: deterministicCellId("h", cells, `${cell.id}_cr`),
        depth: subDepth,
        role: "hypothesis",
        label: hrLabel,
        mathJson: u[2],
        rule: "CaseRight",
        refs: [ref],
        plotted: true,
        lattice: "proved",
        emergeFromId: `row-${cell.id}`,
      });
      const case2Goal = makeSyntheticCell({
        id: deterministicCellId("g", cells, `${gCell.id}_cr`),
        depth: subDepth,
        role: "goal",
        mathJson: gCell.math_json,
        formula: gCell.formula,
        rule: "?",
        tactic: "sorry",
        emergeFromId: `row-${gCell.id}`,
      });
      return {
        title: "∨E (split disjunction into 2 case bars)",
        nextCells: [
          ...cells.slice(0, goalIdx),
          case1Hyp,
          case1Goal,
          case2Hyp,
          case2Goal,
          ...cells.slice(goalIdx + 1),
        ],
      };
    }
  }

  // Existential elimination `h : ∃ k, P(k)` (`∃E` -> introduce witness `k` and `hk : P(k)`)
  if (
    !isCellOpenHole(cell) &&
    cell.role !== "domain" &&
    Array.isArray(u) &&
    unwrapMathJson(u[0]) === "Exists" &&
    u.length === 3
  ) {
    const binderU = unwrapMathJson(u[1]);
    let wVar = "k";
    if (typeof binderU === "string") {
      wVar = binderU;
    } else if (Array.isArray(binderU) && unwrapMathJson(binderU[0]) === "Element" && binderU.length === 3) {
      wVar = String(unwrapMathJson(binderU[1]));
    }
    const ref = cell.label || cell.id;
    const hkLabel = `h${wVar}`;
    const witCell = makeSyntheticCell({
      id: deterministicCellId("c", cells, `ex_${cell.id}`),
      depth: cell.depth,
      role: "claim",
      label: hkLabel,
      mathJson: u[2],
      rule: "∃E",
      refs: [ref],
      tactic: `rcases ${ref} with ⟨${wVar}, ${hkLabel}⟩`,
      plotted: true,
      lattice: "proved",
      emergeFromId: `row-${cell.id}`,
    });
    return {
      title: `∃E (open witness ${wVar})`,
      nextCells: [...cells.slice(0, cellIdx + 1), witCell, ...cells.slice(cellIdx + 1)],
    };
  }

  // Hypothesis conjunction elimination `h : A ∧ B` -> extract `A` and `B`
  if (
    !isCellOpenHole(cell) &&
    cell.role !== "domain" &&
    Array.isArray(u) &&
    unwrapMathJson(u[0]) === "And" &&
    u.length === 3
  ) {
    const ref = cell.label || cell.id;
    const c1 = makeSyntheticCell({
      id: deterministicCellId("c", cells, `${cell.id}_l`),
      depth: cell.depth,
      role: "claim",
      label: `${ref}_l`,
      mathJson: u[1],
      rule: "∧E1",
      refs: [ref],
      tactic: `exact ${ref}.1`,
      emergeFromId: `row-${cell.id}`,
    });
    const c2 = makeSyntheticCell({
      id: deterministicCellId("c", cells, `${cell.id}_r`),
      depth: cell.depth,
      role: "claim",
      label: `${ref}_r`,
      mathJson: u[2],
      rule: "∧E2",
      refs: [ref],
      tactic: `exact ${ref}.2`,
      emergeFromId: `row-${cell.id}`,
    });
    return {
      title: "∧E (project conjuncts)",
      nextCells: [...cells.slice(0, cellIdx + 1), c1, c2, ...cells.slice(cellIdx + 1)],
    };
  }

  // Universal hypothesis specialization `∀E` at the live DomainFigure probed witness `(x, y)`!
  if (
    !isCellOpenHole(cell) &&
    cell.role !== "domain" &&
    Array.isArray(u) &&
    unwrapMathJson(u[0]) === "ForAll" &&
    u.length === 3
  ) {
    const binderU = unwrapMathJson(u[1]);
    const vars: { name: string; sort: string }[] = [];
    const collectVar = (b: MathJson) => {
      const bu = unwrapMathJson(b);
      if (Array.isArray(bu) && unwrapMathJson(bu[0]) === "Element" && bu.length === 3) {
        vars.push({ name: String(unwrapMathJson(bu[1])), sort: String(unwrapMathJson(bu[2])) });
      }
    };
    if (Array.isArray(binderU) && unwrapMathJson(binderU[0]) === "Tuple") {
      binderU.slice(1).forEach(collectVar);
    } else {
      collectVar(binderU);
    }
    if (vars.length > 0) {
      const wx = Math.round(probedWitness?.x ?? 1);
      const wy = Math.round(probedWitness?.y ?? 1);
      const vals = vars.map((v, idx) => {
        const raw = idx === 0 ? wx : wy;
        return v.sort === "NaturalNumbers" ? Math.max(0, raw) : raw;
      });
      const rawBindings = new Map<string, MathJson>();
      vars.forEach((v, idx) => rawBindings.set(v.name, vals[idx]));
      const rawInstMj = substitutePattern(u[2], rawBindings);
      const needsTypedIntAst =
        vars.some((v) => v.sort === "Integers") &&
        !containsIdentifierChars(mathJsonToFormula(rawInstMj));
      const instMj = needsTypedIntAst
        ? (() => {
            const typedBindings = new Map<string, MathJson>();
            let markedFirstInt = false;
            vars.forEach((v, idx) => {
              if (!markedFirstInt && v.sort === "Integers") {
                markedFirstInt = true;
                typedBindings.set(v.name, ["HasType", vals[idx], "Integers"]);
              } else {
                typedBindings.set(v.name, vals[idx]);
              }
            });
            return substitutePattern(u[2], typedBindings);
          })()
        : rawInstMj;
      const instFormula = mathJsonToFormula(instMj);
      const ref = cell.label || cell.id;
      const argsLean = vals.map((n) => (n < 0 ? `(${n})` : `${n}`)).join(" ");
      const instCell = makeSyntheticCell({
        id: deterministicCellId("c", cells, `forall_${cell.id}_${vals.join("_")}`),
        depth: cell.depth,
        role: "claim",
        label: nextStepLabel(cells),
        mathJson: instMj,
        formula: instFormula,
        rule: "∀E",
        refs: [ref],
        tactic: `exact ${ref} ${argsLean}`,
        emergeFromId: `row-${cell.id}`,
      });
      return {
        title: `∀E (instantiate at ${vars.map((v, i) => `${v.name}=${vals[i]}`).join(", ")})`,
        nextCells: [...cells.slice(0, cellIdx + 1), instCell, ...cells.slice(cellIdx + 1)],
      };
    }
  }

  return null;
}

/** Open Base (`n = 0`) and Inductive Step (`k`, `ih : P(k) ⊢ P(k + 1)`) Fitch subordinate bars on `[n ∈ ℕ]`. */
export function computeInductionAction(
  cells: SheetCell[],
  natVar: string,
): { title: string; nextCells: SheetCell[] } | null {
  const goalIdx = cells.findIndex((c) => isCellOpenHole(c));
  if (goalIdx < 0) return null;
  const gCell = cells[goalIdx];
  const subDepth = gCell.depth + 1;
  const stepVar = natVar === "k" ? "m" : "k";

  const baseMj = substitutePattern(gCell.math_json, new Map<string, MathJson>([[natVar, 0]]));
  const ihMj = substitutePattern(gCell.math_json, new Map<string, MathJson>([[natVar, stepVar]]));
  const stepGoalMj = substitutePattern(
    gCell.math_json,
    new Map<string, MathJson>([[natVar, ["Add", stepVar, 1]]]),
  );

  const baseHyp = makeSyntheticCell({
    id: deterministicCellId("h", cells, `${gCell.id}_ind0`),
    depth: subDepth,
    role: "hypothesis",
    label: "base",
    mathJson: ["Equal", natVar, 0],
    rule: "IndBase",
    refs: [natVar],
    plotted: false,
    lattice: "proved",
    emergeFromId: `row-${gCell.id}`,
  });
  const baseGoal = makeSyntheticCell({
    id: deterministicCellId("g", cells, `${gCell.id}_g0`),
    depth: subDepth,
    role: "goal",
    mathJson: baseMj,
    rule: "?",
    tactic: "sorry",
    emergeFromId: `row-${gCell.id}`,
  });
  const stepHyp = makeSyntheticCell({
    id: deterministicCellId("h", cells, `${gCell.id}_inds`),
    depth: subDepth,
    role: "hypothesis",
    label: "ih",
    mathJson: ihMj,
    rule: "IndStep",
    refs: [stepVar],
    plotted: true,
    lattice: "proved",
    emergeFromId: `row-${gCell.id}`,
  });
  const stepGoal = makeSyntheticCell({
    id: deterministicCellId("g", cells, `${gCell.id}_gs`),
    depth: subDepth,
    role: "goal",
    mathJson: stepGoalMj,
    rule: "?",
    tactic: "sorry",
    emergeFromId: `row-${gCell.id}`,
  });

  return {
    title: `Induct on ${natVar}`,
    nextCells: [
      ...cells.slice(0, goalIdx),
      baseHyp,
      baseGoal,
      stepHyp,
      stepGoal,
      ...cells.slice(goalIdx + 1),
    ],
  };
}

// --- 2. Repositional Algebraic Tracks (D2.pdf §6.3), Subformula Linking, & Multi-Layer Row Reorder/Indent (outline.tsx) ---

export interface DragCandidateMove {
  /** `"repositional"`: dragged element keeps its `id` in `previewCells` -> use `d.between` / `d.closest` tracks (`D2.pdf` §6.3).
   *  `"target"`: non-repositional link onto `targetNodeId` -> use `d.dropTarget` + `dragologyEmergeFrom`. */
  mode: "repositional" | "target";
  targetNodeId?: string;
  /** Preview state used during drag (may carry explicit preserved node IDs for repositional interpolation). */
  previewCells?: SheetCell[];
  nextCells: SheetCell[];
  continueNodeId?: string;
  description: string;
}

function unifyPattern(
  pattern: MathJson,
  target: MathJson,
  wildcards: Set<string>,
  bindings: Map<string, MathJson>,
): boolean {
  const p = unwrapMathJson(pattern);
  const t = unwrapMathJson(target);
  if (typeof p === "string" && wildcards.has(p)) {
    const existing = bindings.get(p);
    if (existing !== undefined) {
      return mathJsonEquals(existing, t);
    }
    bindings.set(p, t);
    return true;
  }
  if (Array.isArray(p) && Array.isArray(t)) {
    if (
      p.length === 3 &&
      unwrapMathJson(p[0]) === "Multiply" &&
      mathJsonEquals(p[1], p[2]) &&
      t.length === 3 &&
      unwrapMathJson(t[0]) === "Power" &&
      unwrapMathJson(t[2]) === 2
    ) {
      return unifyPattern(p[1], t[1], wildcards, bindings);
    }
    if (p.length !== t.length) return false;
    return p.every((item, idx) => unifyPattern(item, t[idx], wildcards, bindings));
  }
  return mathJsonEquals(p, t);
}

export function substitutePattern(pattern: MathJson, bindings: Map<string, MathJson>): MathJson {
  const p = unwrapMathJson(pattern);
  if (typeof p === "string" && bindings.has(p)) {
    return stripIntrinsicIds(bindings.get(p)!);
  }
  if (Array.isArray(p)) {
    return [unwrapMathJson(p[0]), ...p.slice(1).map((c) => substitutePattern(c, bindings))];
  }
  return p;
}

export function computeDragMovesForSubformula(
  cells: SheetCell[],
  sourceOcc: SubformulaOccurrence,
): DragCandidateMove[] {
  const moves: DragCandidateMove[] = [];
  const srcCell = cells[sourceOcc.cellIdx];
  if (!srcCell || srcCell.role === "domain") return moves;

  const allOccs: SubformulaOccurrence[] = [];
  cells.forEach((c, idx) => {
    if (c.role === "domain") return;
    const pol: Polarity = isCellOpenHole(c) ? "pos" : "neg";
    allOccs.push(...collectOccurrences(c, idx, pol));
  });

  const srcRef = srcCell.label || `${sourceOcc.cellIdx + 1}`;
  const srcRootU = unwrapMathJson(srcCell.math_json);

  // A. Repositional Algebraic Commutativity & Relational Term Transposition (`graspable-math.tsx` `termDrag`: intrinsic subterm IDs + `d.closest(...).whenFar(state).withFloating()`)
  // 1. Commuting terms inside `Add` or `Multiply` (`A + B` <-> `B + A`, preserving each child's intrinsic `rawNode` ID!)
  if (sourceOcc.path.length >= 1) {
    const parentPath = sourceOcc.path.slice(0, -1);
    const childIdx = sourceOcc.path[sourceOcc.path.length - 1];
    let parentRaw: MathJson = srcCell.math_json;
    for (const step of parentPath) {
      const pu = unwrapMathJson(parentRaw);
      if (Array.isArray(pu) && step < pu.length) parentRaw = pu[step];
    }
    const parentId = getExplicitMathJsonId(parentRaw);
    const parentU = unwrapMathJson(parentRaw);
    if (
      Array.isArray(parentU) &&
      (unwrapMathJson(parentU[0]) === "Add" || unwrapMathJson(parentU[0]) === "Multiply") &&
      parentU.length >= 3 &&
      childIdx >= 1 &&
      childIdx < parentU.length
    ) {
      for (let swapIdx = 1; swapIdx < parentU.length; swapIdx++) {
        if (swapIdx === childIdx) continue;
        if (mathJsonEquals(parentU[childIdx], parentU[swapIdx])) continue;
        const swappedRawArgs = parentU.map((item, idx) => {
          if (idx === swapIdx) return parentU[childIdx];
          if (idx === childIdx) return parentU[swapIdx];
          return item;
        });
        const wrappedParent = parentId
          ? withMathJsonId(swappedRawArgs, parentId)
          : swappedRawArgs;
        const previewMj = replaceAtPath(srcCell.math_json, parentPath, wrappedParent);
        const cleanMj = stripIntrinsicIds(previewMj);
        const previewCell: SheetCell = {
          ...srcCell,
          math_json: previewMj,
          formula: mathJsonToFormula(cleanMj),
        };
        moves.push({
          mode: "repositional",
          previewCells: cells.map((c, i) => (i === sourceOcc.cellIdx ? previewCell : c)),
          nextCells: cells.map((c, i) => (i === sourceOcc.cellIdx ? previewCell : c)),
          description: "Commute algebraic terms",
        });
      }
    }
  }

  // 2. Repositional Relational Term Transposition across `=` / `≤` / `≥` (`graspable-math.tsx` `termDrag`)
  if (
    Array.isArray(srcRootU) &&
    ["Equal", "LessEqual", "GreaterEqual", "Less", "Greater"].includes(
      String(unwrapMathJson(srcRootU[0])),
    ) &&
    srcRootU.length === 3 &&
    sourceOcc.path.length >= 1
  ) {
    const rootId = getExplicitMathJsonId(srcCell.math_json);
    const relHead = String(unwrapMathJson(srcRootU[0]));
    const sideIdx = sourceOcc.path[0]; // 1 = LHS, 2 = RHS
    const otherSideIdx = sideIdx === 1 ? 2 : 1;
    const sideRaw = srcRootU[sideIdx];
    const sideId = getExplicitMathJsonId(sideRaw);
    const sideNode = unwrapMathJson(sideRaw);
    const otherSideRaw = srcRootU[otherSideIdx];
    const otherSideNode = unwrapMathJson(otherSideRaw);

    let movedRaw: MathJson | null = null;
    let newSameSidePreview: MathJson = freshWrap(0, "zero");

    if (
      sourceOcc.path.length >= 2 &&
      Array.isArray(sideNode) &&
      unwrapMathJson(sideNode[0]) === "Add" &&
      sideNode.length >= 3
    ) {
      const termIdx = sourceOcc.path[1];
      if (termIdx >= 1 && termIdx < sideNode.length) {
        movedRaw = sideNode[termIdx];
        const rem = sideNode.filter((_, idx) => idx !== 0 && idx !== termIdx);
        newSameSidePreview =
          rem.length === 1
            ? rem[0]
            : sideId
              ? withMathJsonId(["Add", ...rem], sideId)
              : freshWrap(["Add", ...rem], "sum");
      }
    } else if (unwrapMathJson(sideNode) !== 0) {
      movedRaw = sideRaw;
      newSameSidePreview = freshWrap(0, "zero");
    }

    if (movedRaw !== null) {
      const movedU = unwrapMathJson(movedRaw);
      const negInnerRaw =
        Array.isArray(movedU) && unwrapMathJson(movedU[0]) === "Negate" && movedU.length === 2
          ? movedU[1]
          : null;
      const otherIsZero = otherSideNode === 0;
      const newOtherPreview: MathJson = otherIsZero
        ? negInnerRaw !== null
          ? negInnerRaw
          : freshWrap(["Negate", movedRaw], "neg")
        : negInnerRaw !== null
          ? freshWrap(["Add", otherSideRaw, negInnerRaw], "add")
          : freshWrap(["Subtract", otherSideRaw, movedRaw], "sub");

      const rawRelArr: MathJson =
        sideIdx === 1
          ? [relHead, newSameSidePreview, newOtherPreview]
          : [relHead, newOtherPreview, newSameSidePreview];
      const previewRel: MathJson = rootId ? withMathJsonId(rawRelArr, rootId) : rawRelArr;
      const cleanRel: MathJson = stripIntrinsicIds(previewRel);

      const previewInPlace: SheetCell = {
        ...srcCell,
        math_json: previewRel,
        formula: mathJsonToFormula(cleanRel),
      };
      const previewCells = cells.map((c, i) => (i === sourceOcc.cellIdx ? previewInPlace : c));

      if (isCellOpenHole(srcCell)) {
        const subGoal = makeSyntheticCell({
          id: deterministicCellId("g", cells, `tr_${srcCell.id}_${sourceOcc.path.join("_")}`),
          depth: srcCell.depth,
          role: "claim",
          label: nextStepLabel(cells),
          mathJson: cleanRel,
          rule: "?",
          tactic: "sorry",
          plotted: srcCell.plotted,
          emergeFromId: `row-${srcCell.id}`,
        });
        const closedOrig: SheetCell = {
          ...srcCell,
          rule: "Grind",
          refs: [subGoal.label],
          tactic: "first | omega | grind",
        };
        moves.push({
          mode: "repositional",
          previewCells,
          nextCells: [
            ...cells.slice(0, sourceOcc.cellIdx),
            subGoal,
            closedOrig,
            ...cells.slice(sourceOcc.cellIdx + 1),
          ],
          description: "Transpose term across relation",
        });
      } else {
        const newCell = makeSyntheticCell({
          id: deterministicCellId("c", cells, `tr_${srcCell.id}_${sourceOcc.path.join("_")}`),
          depth: srcCell.depth,
          role: "claim",
          label: nextStepLabel(cells),
          mathJson: cleanRel,
          rule: "Grind",
          refs: [srcRef],
          tactic: "first | omega | grind",
          emergeFromId: `row-${srcCell.id}`,
        });
        moves.push({
          mode: "repositional",
          previewCells,
          nextCells: [
            ...cells.slice(0, sourceOcc.cellIdx + 1),
            newCell,
            ...cells.slice(sourceOcc.cellIdx + 1),
          ],
          description: "Transpose term across relation",
        });
      }
    }
  }

  // B. Chaudhuri Subformula Linking across open Fitch bars (`proof-by-dragging/logic.ts` + `dragologyEmergeFrom`)
  if (!isCellOpenHole(srcCell) && sourceOcc.path.length === 0) {
    for (const dst of allOccs) {
      if (dst.cellIdx === sourceOcc.cellIdx) continue;
      const dstCell = cells[dst.cellIdx];
      const visible =
        dst.cellIdx > sourceOcc.cellIdx
          ? isFitchVisible(cells, sourceOcc.cellIdx, dst.cellIdx)
          : isFitchVisible(cells, dst.cellIdx, sourceOcc.cellIdx);
      if (!visible) continue;

      const dstRootU = unwrapMathJson(dstCell.math_json);

      // 1. Direct goal closure: drag `P` onto open goal `⊢ P`
      if (
        isCellOpenHole(dstCell) &&
        dst.path.length === 0 &&
        mathJsonEquals(srcRootU, dstRootU)
      ) {
        const closedGoal: SheetCell = {
          ...dstCell,
          rule: "Exact",
          refs: [srcRef],
          tactic: `exact ${srcRef}`,
        };
        moves.push({
          mode: "target",
          targetNodeId: dst.nodeId,
          nextCells: cells.map((c, i) => (i === dst.cellIdx ? closedGoal : c)),
          description: `Discharge obligation by ${srcRef}`,
        });
      }

      // 2. Forward Modus Ponens (`→E`): drag `hp : P` onto antecedent `P` of `hpq : P → Q`
      if (
        !isCellOpenHole(dstCell) &&
        Array.isArray(dstRootU) &&
        unwrapMathJson(dstRootU[0]) === "Implies" &&
        dstRootU.length === 3 &&
        dst.path.length === 1 &&
        dst.path[0] === 1 &&
        mathJsonEquals(srcRootU, dstRootU[1])
      ) {
        const insertAt = Math.max(sourceOcc.cellIdx, dst.cellIdx) + 1;
        const targetDepth = Math.max(srcCell.depth, dstCell.depth);
        const alreadyDerived = cells.some(
          (c) => !isCellOpenHole(c) && c.depth <= targetDepth && mathJsonEquals(c.math_json, dstRootU[2]),
        );
        if (!alreadyDerived) {
          const dstRef = dstCell.label || `${dst.cellIdx + 1}`;
          const newId = deterministicCellId("c", cells, `${dstCell.id}_${srcCell.id}`);
          const newLabel = nextStepLabel(cells);
          const derived = makeSyntheticCell({
            id: newId,
            depth: targetDepth,
            role: "claim",
            label: newLabel,
            mathJson: dstRootU[2],
            rule: "→E",
            refs: [dstRef, srcRef],
            tactic: `exact ${dstRef} ${srcRef}`,
            emergeFromId: `row-${dstCell.id}`,
          });
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: [...cells.slice(0, insertAt), derived, ...cells.slice(insertAt)],
            continueNodeId: makeNodeId(newId, []),
            description: `→E (${dstRef}, ${srcRef})`,
          });
        }
      }

      // 3. Forward Negation Elimination (`¬E`): drag `hp : P` onto `hn : ¬P`
      if (
        !isCellOpenHole(dstCell) &&
        Array.isArray(dstRootU) &&
        unwrapMathJson(dstRootU[0]) === "Not" &&
        dstRootU.length === 2 &&
        (dst.path.length === 0 || (dst.path.length === 1 && dst.path[0] === 1)) &&
        mathJsonEquals(srcRootU, dstRootU[1])
      ) {
        const dstRef = dstCell.label || `${dst.cellIdx + 1}`;
        const falseGoalIdx = cells.findIndex(
          (c, gi) =>
            gi > Math.max(sourceOcc.cellIdx, dst.cellIdx) &&
            isCellOpenHole(c) &&
            c.depth === Math.max(srcCell.depth, dstCell.depth) &&
            unwrapMathJson(c.math_json) === "False",
        );
        if (falseGoalIdx >= 0) {
          const closed: SheetCell = {
            ...cells[falseGoalIdx],
            rule: "¬E",
            refs: [dstRef, srcRef],
            tactic: `exact ${dstRef} ${srcRef}`,
          };
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: cells.map((c, i) => (i === falseGoalIdx ? closed : c)),
            description: `¬E (${dstRef}, ${srcRef})`,
          });
        } else {
          const insertAt = Math.max(sourceOcc.cellIdx, dst.cellIdx) + 1;
          const newId = deterministicCellId("c", cells, `bot_${dstCell.id}_${srcCell.id}`);
          const botCell = makeSyntheticCell({
            id: newId,
            depth: Math.max(srcCell.depth, dstCell.depth),
            role: "claim",
            label: nextStepLabel(cells),
            mathJson: "False",
            formula: "False",
            rule: "¬E",
            refs: [dstRef, srcRef],
            tactic: `exact ${dstRef} ${srcRef}`,
            emergeFromId: `row-${dstCell.id}`,
          });
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: [...cells.slice(0, insertAt), botCell, ...cells.slice(insertAt)],
            description: `¬E (${dstRef}, ${srcRef})`,
          });
        }
      }

      // 4. Backward Implication Application: drag `hpq : P → Q` onto open goal `⊢ Q`
      if (
        isCellOpenHole(dstCell) &&
        dst.path.length === 0 &&
        Array.isArray(srcRootU) &&
        unwrapMathJson(srcRootU[0]) === "Implies" &&
        srcRootU.length === 3 &&
        mathJsonEquals(srcRootU[2], dstRootU)
      ) {
        const subId = deterministicCellId("g", cells, `back_${srcCell.id}_${dstCell.id}`);
        const subLabel = nextStepLabel(cells);
        const subGoal = makeSyntheticCell({
          id: subId,
          depth: dstCell.depth,
          role: "claim",
          label: subLabel,
          mathJson: srcRootU[1],
          rule: "?",
          tactic: "sorry",
          emergeFromId: `row-${dstCell.id}`,
        });
        const closedMain: SheetCell = {
          ...dstCell,
          rule: "→E",
          refs: [srcRef, subLabel],
          tactic: `exact ${srcRef} ${subLabel}`,
        };
        moves.push({
          mode: "target",
          targetNodeId: dst.nodeId,
          nextCells: [
            ...cells.slice(0, dst.cellIdx),
            subGoal,
            closedMain,
            ...cells.slice(dst.cellIdx + 1),
          ],
          description: `Back-chain ${srcRef}`,
        });
      }

      // 5. Equality Rewrite (`rw`): drag `heq : L = R` onto matching subterm `L`
      if (
        Array.isArray(srcRootU) &&
        unwrapMathJson(srcRootU[0]) === "Equal" &&
        srcRootU.length === 3 &&
        mathJsonEquals(srcRootU[1], dst.mathJson)
      ) {
        const rewrittenMj = replaceAtPath(dstCell.math_json, dst.path, srcRootU[2]);
        if (isCellOpenHole(dstCell)) {
          const stepId = deterministicCellId("c", cells, `rw_${srcCell.id}_${dstCell.id}`);
          const stepCell = makeSyntheticCell({
            id: stepId,
            depth: dstCell.depth,
            role: "claim",
            label: nextStepLabel(cells),
            mathJson: rewrittenMj,
            rule: "?",
            tactic: "sorry",
            emergeFromId: `row-${dstCell.id}`,
          });
          const closedGoal: SheetCell = {
            ...dstCell,
            rule: "Grind",
            refs: [srcRef, stepCell.label],
            tactic: "first | omega | grind",
          };
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: [
              ...cells.slice(0, dst.cellIdx),
              stepCell,
              closedGoal,
              ...cells.slice(dst.cellIdx + 1),
            ],
            description: `Rewrite via ${srcRef}`,
          });
        } else {
          const newId = deterministicCellId("c", cells, `sub_${srcCell.id}_${dstCell.id}`);
          const rwCell = makeSyntheticCell({
            id: newId,
            depth: Math.max(srcCell.depth, dstCell.depth),
            role: "claim",
            label: nextStepLabel(cells),
            mathJson: rewrittenMj,
            rule: "Grind",
            refs: [dstCell.label || `${dst.cellIdx + 1}`, srcRef],
            tactic: "first | omega | grind",
            emergeFromId: `row-${dstCell.id}`,
          });
          const insertAt = Math.max(sourceOcc.cellIdx, dst.cellIdx) + 1;
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: [...cells.slice(0, insertAt), rwCell, ...cells.slice(insertAt)],
            description: `Substitute ${srcRef}`,
          });
        }
      }

      // 5b. Disjunction Introduction (`∨I1` / `∨I2`): drag `hp : A` onto `⊢ A ∨ B` or `⊢ B ∨ A`
      if (
        isCellOpenHole(dstCell) &&
        Array.isArray(dstRootU) &&
        unwrapMathJson(dstRootU[0]) === "Or" &&
        dstRootU.length === 3 &&
        (mathJsonEquals(srcRootU, dstRootU[1]) || mathJsonEquals(srcRootU, dstRootU[2]))
      ) {
        const isLeft = mathJsonEquals(srcRootU, dstRootU[1]);
        const closedOrGoal: SheetCell = {
          ...dstCell,
          rule: isLeft ? "∨I1" : "∨I2",
          refs: [srcRef],
          tactic: `exact ${isLeft ? "Or.inl" : "Or.inr"} ${srcRef}`,
        };
        moves.push({
          mode: "target",
          targetNodeId: dst.nodeId,
          nextCells: cells.map((c, i) => (i === dst.cellIdx ? closedOrGoal : c)),
          description: `${isLeft ? "∨I1" : "∨I2"} (${srcRef})`,
        });
      }

      // 6. Arithmetic / Ring Discharge: drag established numeric inequality/identity onto open numeric goal
      if (
        isCellOpenHole(dstCell) &&
        dst.path.length === 0 &&
        Array.isArray(srcRootU) &&
        ["LessEqual", "Less", "GreaterEqual", "Greater", "Equal"].includes(
          String(unwrapMathJson(srcRootU[0])),
        ) &&
        Array.isArray(dstRootU) &&
        ["LessEqual", "Less", "GreaterEqual", "Greater", "Equal"].includes(
          String(unwrapMathJson(dstRootU[0])),
        ) &&
        !mathJsonEquals(srcRootU, dstRootU)
      ) {
        const closedGoal: SheetCell = {
          ...dstCell,
          rule: "Grind",
          refs: [srcRef],
          tactic: "first | omega | grind",
        };
        moves.push({
          mode: "target",
          targetNodeId: dst.nodeId,
          nextCells: cells.map((c, i) => (i === dst.cellIdx ? closedGoal : c)),
          description: `Close linear arithmetic obligation with ${srcRef}`,
        });
      }
    }
  }

  // C. Closed Subordinate Proof Generalization ("Eat Itself" directly on FitchStage):
  // Dragging the conclusion `B` (or `L = R`) of a closed, non-refuted, non-erroneous subordinate bar
  // `[assume h : A ... B]` or `[u] ... L(u) = R(u)` exports `A → B` / `∀ u, L(u) = R(u)` to enclosing scope `depth - 1`.
  if (
    !isCellOpenHole(srcCell) &&
    sourceOcc.path.length === 0 &&
    srcCell.depth >= 1 &&
    srcCell.hole_kind !== "error_hole" &&
    srcCell.lattice !== "refuted"
  ) {
    const barDepth = srcCell.depth;
    let barStart = sourceOcc.cellIdx;
    while (barStart > 0 && cells[barStart - 1].depth >= barDepth) {
      barStart -= 1;
    }
    let barEnd = sourceOcc.cellIdx + 1;
    while (barEnd < cells.length && cells[barEnd].depth >= barDepth) {
      barEnd += 1;
    }
    const isLastBodyInClosedBar =
      barEnd < cells.length &&
      cells[barEnd].depth < barDepth &&
      !cells
        .slice(sourceOcc.cellIdx + 1, barEnd)
        .some((c) => c.depth === barDepth && ["claim", "calc", "goal"].includes(c.role));

    if (isLastBodyInClosedBar) {
      const barHyps = cells
        .slice(barStart, barEnd)
        .filter((c) => c.depth === barDepth && c.role === "hypothesis");
      const barWildcards = new Set(
        cells
          .slice(barStart, barEnd)
          .filter((c) => c.depth === barDepth && c.role === "domain" && c.domain?.var)
          .map((c) => c.domain!.var),
      );
      const enclosingDepth = barDepth - 1;

      for (const dst of allOccs) {
        if (dst.cellIdx < barEnd) continue;
        // Enclosing bar `depth - 1` must remain open from `barEnd` to `dst.cellIdx`
        let minBetween = Infinity;
        for (let k = barEnd; k <= dst.cellIdx; k++) {
          minBetween = Math.min(minBetween, cells[k].depth);
        }
        if (minBetween < enclosingDepth) continue;

        const dstCell = cells[dst.cellIdx];
        const dstRootU = unwrapMathJson(dstCell.math_json);

        // 1. Implication Introduction (`→I`): drag conclusion `B` of `[h : A ... B]` onto open goal `⊢ A → B`
        if (
          barHyps.length === 1 &&
          isCellOpenHole(dstCell) &&
          dst.path.length === 0 &&
          Array.isArray(dstRootU) &&
          unwrapMathJson(dstRootU[0]) === "Implies" &&
          dstRootU.length === 3 &&
          mathJsonEquals(unwrapMathJson(barHyps[0].math_json), dstRootU[1]) &&
          mathJsonEquals(srcRootU, dstRootU[2])
        ) {
          const hypRef = barHyps[0].label || `${barStart + 1}`;
          const subIdent = `sub_s_${barHyps[0].id}`;
          const closedImp: SheetCell = {
            ...dstCell,
            rule: "→I",
            refs: [hypRef, srcRef],
            tactic: `exact ${subIdent}`,
          };
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: cells.map((c, i) => (i === dst.cellIdx ? closedImp : c)),
            description: `→I (${hypRef}–${srcRef})`,
          });
        }

        // 2. Generalized Modus Ponens: drag conclusion `B` of closed `[h : A ... B]` onto matching `hp : A`
        if (
          barHyps.length === 1 &&
          !isCellOpenHole(dstCell) &&
          dst.path.length === 0 &&
          mathJsonEquals(unwrapMathJson(barHyps[0].math_json), dstRootU)
        ) {
          const hypRef = barHyps[0].label || `${barStart + 1}`;
          const subIdent = `sub_s_${barHyps[0].id}`;
          const dstRef = dstCell.label || `${dst.cellIdx + 1}`;
          const insertAt = dst.cellIdx + 1;
          const newId = deterministicCellId("c", cells, `submp_${srcCell.id}_${dstCell.id}`);
          const applied = makeSyntheticCell({
            id: newId,
            depth: dstCell.depth,
            role: "claim",
            label: nextStepLabel(cells),
            mathJson: srcCell.math_json,
            rule: "→E",
            refs: [hypRef, srcRef, dstRef],
            tactic: `exact ${subIdent} ${dstRef}`,
            emergeFromId: `row-${srcCell.id}`,
          });
          moves.push({
            mode: "target",
            targetNodeId: dst.nodeId,
            nextCells: [...cells.slice(0, insertAt), applied, ...cells.slice(insertAt)],
            description: `Apply subproof (${hypRef} → ${srcRef}) to ${dstRef}`,
          });
        }

        // 3. Generalized Equational Subproof Rewrite: `[u] ... L(u) = R(u)` dragged onto any matching subterm `L(t)`
        if (
          barHyps.length === 0 &&
          Array.isArray(srcRootU) &&
          unwrapMathJson(srcRootU[0]) === "Equal" &&
          srcRootU.length === 3
        ) {
          const bindings = new Map<string, MathJson>();
          if (unifyPattern(srcRootU[1], dst.mathJson, barWildcards, bindings)) {
            const rhsInst = substitutePattern(srcRootU[2], bindings);
            const rewrittenMj = replaceAtPath(dstCell.math_json, dst.path, rhsInst);
            const insertAt = dst.cellIdx + 1;
            const newId = deterministicCellId("c", cells, `subrw_${srcCell.id}_${dstCell.id}`);
            const rwCell = makeSyntheticCell({
              id: newId,
              depth: dstCell.depth,
              role: "claim",
              label: nextStepLabel(cells),
              mathJson: rewrittenMj,
              rule: "Grind",
              refs: [dstCell.label || `${dst.cellIdx + 1}`, srcRef],
              tactic: "first | omega | grind",
              emergeFromId: `row-${srcCell.id}`,
            });
            moves.push({
              mode: "target",
              targetNodeId: dst.nodeId,
              nextCells: [...cells.slice(0, insertAt), rwCell, ...cells.slice(insertAt)],
              description: `Rewrite via subproof ${srcRef}`,
            });
          }
        }
      }
    }
  }

  return moves;
}

/**
 * Multi-layer Fitch row & subordinate-bar 2D outline moves (`Dragology` `src/demos/outline.tsx`:
 * `removeById` subtree extraction + `insertAtAllPositions` across all valid `(pos, depth)` coordinates).
 */
export function computeRowOutlineMoves(
  cells: SheetCell[],
  fullIdx: number,
): { states: SheetCell[][]; withoutState: SheetCell[] } {
  const moved = cells[fullIdx];
  if (!moved || (moved.depth === 0 && (moved.role === "domain" || moved.role === "hypothesis"))) {
    return { states: [], withoutState: cells };
  }
  const firstMutable = cells.findIndex(
    (c) => !(c.depth === 0 && (c.role === "domain" || c.role === "hypothesis")),
  );
  if (firstMutable < 0) return { states: [], withoutState: cells };

  // `outline.tsx` `removeById`: dragging a subordinate bar's leading hypothesis moves its entire subordinate block!
  let blockEnd = fullIdx + 1;
  if (moved.depth >= 1 && moved.role === "hypothesis") {
    let sawBody = false;
    while (blockEnd < cells.length) {
      const nxt = cells[blockEnd];
      if (nxt.depth < moved.depth) break;
      if (nxt.depth === moved.depth && nxt.role === "hypothesis" && sawBody) break;
      if (nxt.role !== "hypothesis" && nxt.role !== "domain") sawBody = true;
      blockEnd++;
    }
  }
  const block = cells.slice(fullIdx, blockEnd);
  const baseDepth = moved.depth;
  const without = [...cells.slice(0, fullIdx), ...cells.slice(blockEnd)];
  const canDelete = moved.role !== "goal" && block.every((c) => c.role !== "goal");
  const withoutState = canDelete && without.length > 0 ? without : cells;

  const states: SheetCell[][] = [];
  const seenKeys = new Set<string>();

  for (let pos = firstMutable; pos <= without.length; pos++) {
    const prevCell = pos > 0 ? without[pos - 1] : null;
    const prevDepth = prevCell && prevCell.role !== "domain" ? prevCell.depth : 0;
    const nextCell = pos < without.length ? without[pos] : null;
    const nextDepth = nextCell && nextCell.role !== "domain" ? nextCell.depth : 0;
    // Allow indenting up to `prevDepth + 1` (opening/entering a subordinate bar) or matching `nextDepth`,
    // and outdenting all the way to `0` (`1` for a subordinate hypothesis header).
    const minD = moved.role === "hypothesis" ? 1 : 0;
    const maxD = Math.min(5, Math.max(prevDepth + 1, nextDepth));
    for (let d = minD; d <= maxD; d++) {
      const key = `${pos}:${d}`;
      if (seenKeys.has(key)) continue;
      seenKeys.add(key);
      const delta = d - baseDepth;
      const shiftedBlock = block.map((c) => ({
        ...c,
        depth: Math.max(c.role === "hypothesis" ? 1 : 0, Math.min(5, c.depth + delta)),
      }));
      states.push([...without.slice(0, pos), ...shiftedBlock, ...without.slice(pos)]);
    }
  }
  return { states, withoutState };
}

export function computeRuleApplications(
  cells: SheetCell[],
  rule: TheoryRule,
): { label: string; nextCells: SheetCell[] }[] {
  const results: { label: string; nextCells: SheetCell[] }[] = [];
  const wilds = new Set(rule.wildcards);
  const fromU = unwrapMathJson(rule.from_math_json);

  const allOccs: SubformulaOccurrence[] = [];
  cells.forEach((c, idx) => {
    if (c.role === "domain") return;
    allOccs.push(...collectOccurrences(c, idx, isCellOpenHole(c) ? "pos" : "neg"));
  });

  if (fromU === "Nothing" && rule.wildcards.length === 1) {
    const wName = rule.wildcards[0];
    const seen = new Set<string>();
    const candidateTerms: { term: MathJson; anchorIdx: number }[] = [];

    // Include `v1 - v2` difference of flagged numeric variables (e.g. `a - b` for completing the square)
    const numVars = cells
      .filter((c) => c.role === "domain" && c.domain && c.domain.sort !== "Booleans")
      .map((c) => c.domain!.var);
    const defaultAnchorIdx = Math.max(
      0,
      cells.findIndex((c) => isCellOpenHole(c)),
    );
    if (numVars.length >= 2) {
      candidateTerms.push({
        term: ["Subtract", numVars[0], numVars[1]],
        anchorIdx: defaultAnchorIdx,
      });
    }

    for (const dst of allOccs) {
      const u = dst.mathJson;
      if (typeof u === "number") continue;
      if (
        Array.isArray(u) &&
        [
          "LessEqual",
          "Less",
          "GreaterEqual",
          "Greater",
          "Equal",
          "Implies",
          "And",
          "Or",
          "Not",
          "ForAll",
          "Exists",
          "Element",
          "HasType",
        ].includes(String(unwrapMathJson(u[0])))
      ) {
        continue;
      }
      if (
        typeof u === "string" &&
        ["Integers", "NaturalNumbers", "Rationals", "RealNumbers", "Booleans", "True", "False"].includes(u)
      ) {
        continue;
      }
      candidateTerms.push({ term: u, anchorIdx: dst.cellIdx });
    }

    for (const { term, anchorIdx } of candidateTerms) {
      const bindings = new Map<string, MathJson>([[wName, term]]);
      const instMj = substitutePattern(rule.to_math_json, bindings);
      const instFormula = mathJsonToFormula(instMj);
      if (seen.has(instFormula)) continue;
      seen.add(instFormula);

      const argFormula = mathJsonToFormula(term, 95);
      const dstCell = cells[anchorIdx] ?? cells[cells.length - 1];
      const insertAt = isCellOpenHole(dstCell) ? anchorIdx : anchorIdx + 1;
      const newCell = makeSyntheticCell({
        id: deterministicCellId("c", cells, `rl_${rule.id}_${seen.size}`),
        depth: dstCell.depth,
        role: "claim",
        label: nextStepLabel(cells),
        mathJson: instMj,
        formula: instFormula,
        rule: "Have",
        tactic: rule.lean_lemma ? `exact ${rule.lean_lemma} ${argFormula}` : "omega",
        plotted: true,
      });
      results.push({
        label: `${wName} := ${mathJsonToFormula(term)}`,
        nextCells: [...cells.slice(0, insertAt), newCell, ...cells.slice(insertAt)],
      });
    }
    return results.slice(0, 6);
  }

  const seenEq = new Set<string>();
  for (const dst of allOccs) {
    const bindings = new Map<string, MathJson>();
    if (!unifyPattern(fromU, dst.mathJson, wilds, bindings)) continue;
    const rhsInst = substitutePattern(rule.to_math_json, bindings);
    const eqMj: MathJson = ["Equal", dst.mathJson, rhsInst];
    const eqFormula = mathJsonToFormula(eqMj);
    if (seenEq.has(eqFormula)) continue;
    seenEq.add(eqFormula);

    const dstCell = cells[dst.cellIdx];
    const argsStr = rule.wildcards
      .map((w) => (bindings.has(w) ? mathJsonToFormula(bindings.get(w)!, 95) : ""))
      .filter(Boolean)
      .join(" ");
    const insertAt = isCellOpenHole(dstCell) ? dst.cellIdx : dst.cellIdx + 1;
    const eqCell = makeSyntheticCell({
      id: deterministicCellId("c", cells, `eq_${rule.id}_${dst.nodeId}`),
      depth: dstCell.depth,
      role: "claim",
      label: nextStepLabel(cells),
      mathJson: eqMj,
      formula: eqFormula,
      rule: "Have",
      tactic: rule.lean_lemma ? `exact ${rule.lean_lemma} ${argsStr}`.trim() : "omega",
      plotted: true,
    });
    results.push({
      label: eqFormula,
      nextCells: [...cells.slice(0, insertAt), eqCell, ...cells.slice(insertAt)],
    });
  }
  return results.slice(0, 6);
}

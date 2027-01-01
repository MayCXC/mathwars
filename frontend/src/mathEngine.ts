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
  env: Record<string, number>,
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
  return null;
}

/** Return signed scalar margin `rhs - lhs` for an inequality/equation so 2D regions shade `margin < 0` as countermodels. */
export function evalRelationMargin(
  node: MathJson,
  env: Record<string, number>,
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
  mathJson: MathJson;
  polarity: Polarity;
}

export function isCellOpenHole(c: SheetCell): boolean {
  return (
    c.role === "goal" &&
    (c.rule === "?" || c.rule === "hole" || c.tactic === "sorry" || c.tactic === "?")
  );
}

/** Fitch 1952 subordinate bar visibility: prior row `i < targetIdx` is visible iff `min_{i..targetIdx} depth >= depth[i]`. */
export function isFitchVisible(cells: SheetCell[], fromIdx: number, atIdx: number): boolean {
  if (fromIdx >= atIdx) return false;
  const reqDepth = cells[fromIdx].depth;
  for (let k = fromIdx; k <= atIdx; k++) {
    if (cells[k].depth < reqDepth) return false;
  }
  return true;
}

export function makeNodeId(cellId: string, path: number[]): string {
  return path.length === 0 ? `${cellId}::root` : `${cellId}::${path.join(".")}`;
}

export function collectOccurrences(
  cell: SheetCell,
  cellIdx: number,
  rootPolarity: Polarity,
): SubformulaOccurrence[] {
  const out: SubformulaOccurrence[] = [];
  const walk = (node: MathJson, path: number[], pol: Polarity) => {
    const u = unwrapMathJson(node);
    if (u === "Nothing") return;
    out.push({
      nodeId: makeNodeId(cell.id, path),
      cellId: cell.id,
      cellIdx,
      path,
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
  const u = unwrapMathJson(root);
  if (path.length === 0) return replacement;
  if (!Array.isArray(u)) return root;
  const [headIdx, ...rest] = path;
  return u.map((item, idx) => (idx === headIdx ? replaceAtPath(item, rest, replacement) : item));
}

function deterministicCellId(prefix: string, cells: SheetCell[], tag: string): string {
  const clean = tag.replace(/[^A-Za-z0-9_]/g, "");
  return `${prefix}${cells.length}_${clean}`;
}

function nextStepLabel(cells: SheetCell[], suffix = ""): string {
  const used = new Set(cells.map((c) => c.label).filter(Boolean));
  let n = cells.filter((c) => c.role !== "domain").length;
  while (used.has(`h${n}${suffix}`)) n += 1;
  return `h${n}${suffix}`;
}

function makeSyntheticCell(partial: {
  id: string;
  depth: number;
  role: SheetCell["role"];
  label?: string;
  mathJson: MathJson;
  formula?: string;
  rule: string;
  refs?: string[];
  tactic?: string;
  status?: SheetCell["status"];
}): SheetCell {
  const formula = partial.formula ?? mathJsonToFormula(partial.mathJson);
  return {
    id: partial.id,
    depth: partial.depth,
    role: partial.role,
    label: partial.label ?? "",
    formula,
    math_json: partial.mathJson,
    latex: "",
    rule: partial.rule,
    refs: partial.refs ?? [],
    tactic: partial.tactic ?? "",
    plotted: false,
    domain: null,
    status: partial.status ?? "undecided",
    status_label: partial.status === "proved" ? "Proved" : "Undecided",
    w_pos: null,
    w_neg: null,
    scope_error: "",
    reflection_note: "",
  };
}

// --- 1. Root Connective Introductions on Open Fitch Goal Holes (`→I`, `¬I`, `∀I`, `∧I`, `∧E`, `∨E`) ---

export function computeRootConnectiveAction(
  cells: SheetCell[],
  cellIdx: number,
): { title: string; nextCells: SheetCell[] } | null {
  const cell = cells[cellIdx];
  if (!cell) return null;
  const u = unwrapMathJson(cell.math_json);

  // Open goal hole introductions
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
        status: "proved",
      });
      const subGoal = makeSyntheticCell({
        id: gId,
        depth: subDepth,
        role: "goal",
        mathJson: u[2],
        rule: "?",
        tactic: "sorry",
      });
      const next = [...cells.slice(0, cellIdx), hyp, subGoal, ...cells.slice(cellIdx + 1)];
      return { title: "→I (open subordinate proof)", nextCells: next };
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
        status: "proved",
      });
      const subGoal = makeSyntheticCell({
        id: gId,
        depth: subDepth,
        role: "goal",
        mathJson: "False",
        formula: "False",
        rule: "?",
        tactic: "sorry",
      });
      const next = [...cells.slice(0, cellIdx), hyp, subGoal, ...cells.slice(cellIdx + 1)];
      return { title: "¬I (assume toward ⊥)", nextCells: next };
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
      });
      const g2 = makeSyntheticCell({
        id: deterministicCellId("g", cells, `${cell.id}_b`),
        depth: cell.depth,
        role: "claim",
        label: nextStepLabel(cells, "b"),
        mathJson: u[2],
        rule: "?",
        tactic: "sorry",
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
    });
    return {
      title: "∧E (project conjuncts)",
      nextCells: [...cells.slice(0, cellIdx + 1), c1, c2, ...cells.slice(cellIdx + 1)],
    };
  }

  return null;
}

// --- 2. Subformula Linking + Algebraic Drag-Rewriting + Subproof/Theory Pattern Rules ---

export interface DragCandidateMove {
  targetNodeId: string;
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
    // Handle `u * u` matching `Power(x, 2)` seamlessly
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

function substitutePattern(pattern: MathJson, bindings: Map<string, MathJson>): MathJson {
  const p = unwrapMathJson(pattern);
  if (typeof p === "string" && bindings.has(p)) {
    return bindings.get(p)!;
  }
  if (Array.isArray(p)) {
    return [p[0], ...p.slice(1).map((c) => substitutePattern(c, bindings))];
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

  // A. Chaudhuri Subformula Linking across open Fitch bars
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

      // 1. Direct goal closure: drag `P` onto open goal `? : P`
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
        const nextCells = cells.map((c, i) => (i === dst.cellIdx ? closedGoal : c));
        moves.push({
          targetNodeId: dst.nodeId,
          nextCells,
          description: `Discharge goal by ${srcRef}`,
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
          });
          const nextCells = [
            ...cells.slice(0, insertAt),
            derived,
            ...cells.slice(insertAt),
          ];
          moves.push({
            targetNodeId: dst.nodeId,
            nextCells,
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
        // Check if there is an open `? : False` goal in the same scope to close directly!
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
          });
          moves.push({
            targetNodeId: dst.nodeId,
            nextCells: [...cells.slice(0, insertAt), botCell, ...cells.slice(insertAt)],
            description: `¬E (${dstRef}, ${srcRef})`,
          });
        }
      }

      // 4. Backward Implication Application: drag `hpq : P → Q` onto open goal `? : Q`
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
        });
        const closedMain: SheetCell = {
          ...dstCell,
          rule: "→E",
          refs: [srcRef, subLabel],
          tactic: `exact ${srcRef} ${subLabel}`,
        };
        moves.push({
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

      // 5. Equality Rewrite (`rw`): drag `heq : L = R` onto matching subterm `L` in another line or open goal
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
          });
          const closedGoal: SheetCell = {
            ...dstCell,
            rule: "Omega",
            refs: [srcRef, stepCell.label],
            tactic: "omega",
          };
          moves.push({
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
            rule: "Omega",
            refs: [dstCell.label || `${dst.cellIdx + 1}`, srcRef],
            tactic: "omega",
          });
          const insertAt = Math.max(sourceOcc.cellIdx, dst.cellIdx) + 1;
          moves.push({
            targetNodeId: dst.nodeId,
            nextCells: [...cells.slice(0, insertAt), rwCell, ...cells.slice(insertAt)],
            description: `Substitute ${srcRef}`,
          });
        }
      }

      // 6. Linear Arithmetic Discharge: drag established numeric inequality/identity onto open numeric inequality goal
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
          rule: "Omega",
          refs: [srcRef],
          tactic: "omega",
        };
        moves.push({
          targetNodeId: dst.nodeId,
          nextCells: cells.map((c, i) => (i === dst.cellIdx ? closedGoal : c)),
          description: `Close linear arithmetic goal with ${srcRef}`,
        });
      }
    }
  }

  // B. Graspable-Math Algebraic Term Transpose Across `=` / `≤` / `≥`
  if (
    Array.isArray(srcRootU) &&
    ["Equal", "LessEqual", "GreaterEqual", "Less", "Greater"].includes(
      String(unwrapMathJson(srcRootU[0])),
    ) &&
    srcRootU.length === 3 &&
    sourceOcc.path.length === 2
  ) {
    const relHead = String(unwrapMathJson(srcRootU[0]));
    const sideIdx = sourceOcc.path[0]; // 1 = LHS, 2 = RHS
    const termIdx = sourceOcc.path[1];
    const sideNode = unwrapMathJson(srcRootU[sideIdx]);
    const otherSideIdx = sideIdx === 1 ? 2 : 1;
    const otherSideNode = unwrapMathJson(srcRootU[otherSideIdx]);
    if (Array.isArray(sideNode) && unwrapMathJson(sideNode[0]) === "Add" && sideNode.length >= 3) {
      const movedTerm = sideNode[termIdx];
      const remainingTerms = sideNode.filter((_, idx) => idx !== 0 && idx !== termIdx);
      const newSameSide: MathJson =
        remainingTerms.length === 1 ? remainingTerms[0] : ["Add", ...remainingTerms];
      const negatedMoved: MathJson =
        Array.isArray(movedTerm) && unwrapMathJson(movedTerm[0]) === "Negate" && movedTerm.length === 2
          ? movedTerm[1]
          : ["Subtract", otherSideNode, movedTerm];
      const newOtherSide: MathJson =
        Array.isArray(movedTerm) && unwrapMathJson(movedTerm[0]) === "Negate" && movedTerm.length === 2
          ? ["Add", otherSideNode, movedTerm[1]]
          : negatedMoved;
      const newRel: MathJson =
        sideIdx === 1
          ? [relHead, newSameSide, newOtherSide]
          : [relHead, newOtherSide, newSameSide];
      const otherTargetId = makeNodeId(srcCell.id, [otherSideIdx]);

      if (isCellOpenHole(srcCell)) {
        const subGoal = makeSyntheticCell({
          id: deterministicCellId("g", cells, `tr_${srcCell.id}_${termIdx}`),
          depth: srcCell.depth,
          role: "claim",
          label: nextStepLabel(cells),
          mathJson: newRel,
          rule: "?",
          tactic: "sorry",
        });
        const closedOrig: SheetCell = {
          ...srcCell,
          rule: "Omega",
          refs: [subGoal.label],
          tactic: "omega",
        };
        moves.push({
          targetNodeId: otherTargetId,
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
          id: deterministicCellId("c", cells, `tr_${srcCell.id}_${termIdx}`),
          depth: srcCell.depth,
          role: "claim",
          label: nextStepLabel(cells),
          mathJson: newRel,
          rule: "Omega",
          refs: [srcRef],
          tactic: "omega",
        });
        moves.push({
          targetNodeId: otherTargetId,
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

  return moves;
}

export function computeDragMovesForRule(
  cells: SheetCell[],
  rule: TheoryRule,
): DragCandidateMove[] {
  const moves: DragCandidateMove[] = [];
  const wilds = new Set(rule.wildcards);
  const fromU = unwrapMathJson(rule.from_math_json);

  const allOccs: SubformulaOccurrence[] = [];
  cells.forEach((c, idx) => {
    if (c.role === "domain") return;
    allOccs.push(...collectOccurrences(c, idx, isCellOpenHole(c) ? "pos" : "neg"));
  });

  // Case 1: Zero-premise universal lemma (e.g. `0 ≤ u²`) dragged onto any term `T` to instantiate `u := T`
  if (fromU === "Nothing" && rule.wildcards.length === 1) {
    const wName = rule.wildcards[0];
    const seenFormulas = new Set<string>();
    for (const dst of allOccs) {
      const u = dst.mathJson;
      // Offer non-boolean arithmetic subterms (like `a - b`, `a`, `b`)
      if (
        Array.isArray(u) &&
        ["LessEqual", "Less", "GreaterEqual", "Greater", "Equal", "Implies", "And", "Or", "Not", "ForAll", "Exists"].includes(
          String(unwrapMathJson(u[0])),
        )
      ) {
        continue;
      }
      if (typeof u === "string" && ["Integers", "NaturalNumbers", "Booleans", "True", "False"].includes(u)) {
        continue;
      }
      const bindings = new Map<string, MathJson>([[wName, u]]);
      const instMj = substitutePattern(rule.to_math_json, bindings);
      const instFormula = mathJsonToFormula(instMj);
      if (seenFormulas.has(instFormula)) continue;
      seenFormulas.add(instFormula);

      const argFormula = mathJsonToFormula(u, 95);
      const dstCell = cells[dst.cellIdx];
      const insertAt = isCellOpenHole(dstCell) ? dst.cellIdx : dst.cellIdx + 1;
      const newCell = makeSyntheticCell({
        id: deterministicCellId("c", cells, `rl_${rule.id}_${dst.nodeId}`),
        depth: dstCell.depth,
        role: "claim",
        label: nextStepLabel(cells),
        mathJson: instMj,
        formula: instFormula,
        rule: "Have",
        tactic: rule.lean_lemma ? `exact ${rule.lean_lemma} ${argFormula}` : "omega",
      });
      moves.push({
        targetNodeId: dst.nodeId,
        nextCells: [...cells.slice(0, insertAt), newCell, ...cells.slice(insertAt)],
        description: `Instantiate ${rule.label} at ${argFormula}`,
      });
    }
    return moves;
  }

  // Case 2: Pattern-matching rewrite/implication rule `Pattern(from) -> Pattern(to)`
  for (const dst of allOccs) {
    const bindings = new Map<string, MathJson>();
    if (!unifyPattern(fromU, dst.mathJson, wilds, bindings)) continue;
    const rhsInst = substitutePattern(rule.to_math_json, bindings);
    const dstCell = cells[dst.cellIdx];
    const argsStr = rule.wildcards
      .map((w) => (bindings.has(w) ? mathJsonToFormula(bindings.get(w)!, 95) : ""))
      .filter(Boolean)
      .join(" ");

    // Emit the instantiated equality lemma `fromInst = rhsInst` (or rewritten line) right into the Fitch derivation
    const eqMj: MathJson = ["Equal", dst.mathJson, rhsInst];
    const insertAt = isCellOpenHole(dstCell) ? dst.cellIdx : dst.cellIdx + 1;
    const eqCell = makeSyntheticCell({
      id: deterministicCellId("c", cells, `eq_${rule.id}_${dst.nodeId}`),
      depth: dstCell.depth,
      role: "claim",
      label: nextStepLabel(cells),
      mathJson: eqMj,
      rule: "Have",
      tactic: rule.lean_lemma ? `exact ${rule.lean_lemma} ${argsStr}`.trim() : "omega",
    });
    moves.push({
      targetNodeId: dst.nodeId,
      nextCells: [...cells.slice(0, insertAt), eqCell, ...cells.slice(insertAt)],
      description: `Apply ${rule.label}`,
    });
  }

  return moves;
}

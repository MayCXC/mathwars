import katex from "katex";
import "katex/dist/katex.min.css";
import React, { useCallback, useEffect, useMemo, useState } from "react";
import {
  expandHoleBranches,
  generateSequent,
  getSequent,
  getSequentDag,
  getSolutions,
  listSequents,
  probeRowDraft,
  stepDag,
  subscribeSequentDag,
  voteSolution,
} from "./api";
import { DomainFigure, type WitnessPointState } from "./DomainFigure";
import {
  extractTrailingSymbolQuery,
  parseFormulaToMathJson,
  splitTopLevelLabel,
  splitTrailingCitation,
  splitWhitespace,
  tryParseAssumePrefix,
} from "./formulaParser";
import {
  FitchStage,
  type InlineRowEditTarget,
  type LiveRowProbeFeedback,
} from "./FitchStage";
import {
  computeInductionAction,
  computeRootConnectiveAction,
  computeRuleApplications,
  isCellOpenHole,
  mathJsonEquals,
  mathJsonToFormula,
  unwrapMathJson,
} from "./mathEngine";
import type {
  ProofNode,
  SequentDetail,
  SequentSummary,
  SheetCell,
  SolutionsResponse,
} from "./types";

function renderKatexInline(latex: string): string {
  try {
    return katex.renderToString(latex, { throwOnError: false, displayMode: false });
  } catch {
    return latex;
  }
}

const _BARE_TACTIC_WORDS = new Set([
  "omega",
  "grind",
  "decide",
  "rfl",
  "trivial",
  "assumption",
  "linarith",
  "ring",
  "simp",
  "contradiction",
  "constructor",
  "left",
  "right",
  "exact?",
  "apply?",
  "simp?",
]);

const _TACTIC_PREFIXES = [
  "exact ",
  "apply ",
  "rw ",
  "simp ",
  "refine ",
  "rcases ",
  "cases ",
  "intro ",
  "by_contra",
  "by_cases ",
  "induction ",
  "exists ",
  "use ",
  "first ",
];

const _FITCH_RULES = new Set([
  "→e",
  "->e",
  "mp",
  "→i",
  "->i",
  "∧i",
  "/\\i",
  "∧e1",
  "∧el",
  "∧e2",
  "∧er",
  "∨i1",
  "∨il",
  "∨i2",
  "∨ir",
  "¬e",
  "~e",
  "¬i",
  "~i",
  "⊥e",
  "reit",
  "reiterate",
  "exact",
  "have",
]);

function parseJustificationSpec(citeRaw: string): {
  rule: string;
  refs: string[];
  tactic: string;
} {
  const cite = citeRaw.trim();
  if (!cite || cite === "?" || cite.toLowerCase() === "sorry") {
    return { rule: "?", refs: [], tactic: "sorry" };
  }
  if (cite.includes(":")) {
    const idx = cite.indexOf(":");
    const r = cite.slice(0, idx).trim() || "Have";
    const t = cite.slice(idx + 1).trim();
    return { rule: r, refs: [], tactic: t };
  }
  const low = cite.toLowerCase();
  if (_BARE_TACTIC_WORDS.has(low)) {
    const prettyRule = cite.endsWith("?") ? cite : cite[0].toUpperCase() + cite.slice(1);
    return { rule: prettyRule, refs: [], tactic: low };
  }
  if (low.startsWith("exists ") || low.startsWith("use ")) {
    const witnessExpr = splitWhitespace(cite).slice(1).join(" ").trim();
    return {
      rule: "∃I",
      refs: [witnessExpr],
      tactic: `exact ⟨${witnessExpr}, by first | rfl | omega | grind | decide⟩`,
    };
  }
  if (_TACTIC_PREFIXES.some((p) => low.startsWith(p)) || cite.includes(";")) {
    const headWord = splitWhitespace(cite)[0] || "Tactic";
    const prettyRule = headWord[0].toUpperCase() + headWord.slice(1);
    return { rule: prettyRule, refs: [], tactic: cite };
  }
  const parts = splitWhitespace(cite);
  const head = parts[0] || "Have";
  if (parts.length > 1) {
    const refs = parts
      .slice(1)
      .join(" ")
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
    return { rule: head, refs, tactic: "" };
  }
  return { rule: head, refs: [], tactic: "" };
}

function looksLikeJustificationOnly(s: string, inScopeLabels: Set<string>): boolean {
  const low = s.toLowerCase();
  if (_BARE_TACTIC_WORDS.has(low)) return true;
  if (_TACTIC_PREFIXES.some((p) => low.startsWith(p))) return true;
  const firstWord = splitWhitespace(low)[0] ?? "";
  if (_FITCH_RULES.has(firstWord)) return true;
  // Bare comma-separated in-scope hypothesis labels, e.g. `hpq, hp`
  const toks = s.split(",").map((x) => x.trim()).filter(Boolean);
  if (toks.length >= 1 && toks.every((t) => inScopeLabels.has(t))) return true;
  return false;
}

class StageErrorBoundary extends React.Component<
  { resetKey: string; children: React.ReactNode },
  { errorMsg: string }
> {
  constructor(props: { resetKey: string; children: React.ReactNode }) {
    super(props);
    this.state = { errorMsg: "" };
  }

  static getDerivedStateFromError(err: unknown) {
    return { errorMsg: err instanceof Error ? err.message : String(err) };
  }

  componentDidUpdate(prevProps: { resetKey: string }) {
    if (prevProps.resetKey !== this.props.resetKey && this.state.errorMsg) {
      this.setState({ errorMsg: "" });
    }
  }

  render() {
    if (this.state.errorMsg) {
      return (
        <div style={{ padding: "0.75rem 0", color: "var(--ink-refuted)", fontSize: "0.92rem" }}>
          Stage render error: {this.state.errorMsg}
        </div>
      );
    }
    return this.props.children;
  }
}

function parseInlineLineInput(
  raw: string,
  defaultDepth: number,
  existingCell?: SheetCell | null,
  inScopeLabels: Set<string> = new Set(),
): Partial<SheetCell> & { rawLean?: string } {
  const trimmed = raw.trim();
  if (
    !existingCell &&
    (trimmed.startsWith("induction ") ||
      trimmed.startsWith("rcases ") ||
      trimmed.startsWith("by_cases ") ||
      trimmed.startsWith("refine ") ||
      trimmed.includes("\n"))
  ) {
    return { rawLean: trimmed };
  }

  // When justifying/editing an existing row, bare tactics or Fitch citations (`omega`, `exact ...`, `→E hpq, hp`, `hpq, hp`)
  // update the row's justification WITHOUT overwriting its formula, role, or label!
  if (existingCell) {
    const unwrapBracket =
      trimmed.startsWith("[") && trimmed.endsWith("]")
        ? trimmed.slice(1, -1).trim()
        : trimmed;
    if (looksLikeJustificationOnly(unwrapBracket, inScopeLabels)) {
      const toks = unwrapBracket.split(",").map((x) => x.trim()).filter(Boolean);
      const j =
        toks.length >= 1 && toks.every((t) => inScopeLabels.has(t))
          ? { rule: toks.length >= 2 ? "→E" : "Exact", refs: toks, tactic: `exact ${toks.join(" ")}` }
          : parseJustificationSpec(unwrapBracket);
      return {
        depth: defaultDepth,
        role: existingCell.role,
        label: existingCell.label,
        formula: existingCell.formula,
        rule: j.rule,
        refs: j.refs,
        tactic: j.tactic,
      };
    }
  }

  const parsedAssume = tryParseAssumePrefix(trimmed);
  if (parsedAssume) {
    return {
      depth: Math.max(1, defaultDepth),
      role: "hypothesis",
      label: parsedAssume.label ?? existingCell?.label ?? "h",
      formula: parsedAssume.formula,
      rule: "Hypothesis",
      refs: [],
      tactic: "",
    };
  }

  const { body: rawBody, citation } = splitTrailingCitation(trimmed);
  const body = rawBody;
  const hasExplicitCite = citation !== null;
  const just =
    citation !== null
      ? parseJustificationSpec(citation)
      : {
          rule: existingCell ? existingCell.rule : "?",
          refs: existingCell ? existingCell.refs : ([] as string[]),
          tactic: existingCell ? existingCell.tactic : "sorry",
        };

  const splitLabel = splitTopLevelLabel(body);
  if (splitLabel.kind === "let") {
    return {
      depth: defaultDepth,
      role: "let",
      label: splitLabel.label,
      formula: splitLabel.rhs,
      rule: "Let",
      refs: [],
      tactic: hasExplicitCite && just.tactic ? just.tactic : "rfl",
    };
  }

  const preservedRole = existingCell?.role === "goal" ? "goal" : "claim";
  if (splitLabel.kind === "claim" && preservedRole !== "goal") {
    return {
      depth: defaultDepth,
      role: "claim",
      label: splitLabel.label,
      formula: splitLabel.rhs,
      rule: just.rule,
      refs: just.refs,
      tactic: just.tactic,
    };
  }

  // If the user typed a bare tactic in `+ add step` (e.g. `omega` or `exact MathWars.int_am_gm a b`), target the open goal!
  if (!existingCell && !hasExplicitCite && looksLikeJustificationOnly(body, inScopeLabels)) {
    const j = parseJustificationSpec(body);
    return {
      depth: defaultDepth,
      role: "goal",
      label: "",
      formula: "",
      rule: j.rule,
      refs: j.refs,
      tactic: j.tactic,
    };
  }

  return {
    depth: defaultDepth,
    role: preservedRole,
    label: existingCell?.label ?? "",
    formula: body,
    rule: just.rule,
    refs: just.refs,
    tactic: just.tactic,
  };
}

export function App() {
  const [darkMode, setDarkMode] = useState<boolean>(
    () =>
      typeof window !== "undefined" &&
      window.matchMedia?.("(prefers-color-scheme: dark)").matches,
  );
  const [sequents, setSequents] = useState<SequentSummary[]>([]);
  const [activeSequent, setActiveSequent] = useState<SequentDetail | null>(null);
  const [dagNodes, setDagNodes] = useState<ProofNode[]>([]);
  const [activeStateId, setActiveStateId] = useState<string>("");
  const [solutions, setSolutions] = useState<SolutionsResponse | null>(null);
  const [solutionAxis, setSolutionAxis] = useState<"balanced" | "clear" | "clever">("balanced");
  const [witness, setWitness] = useState<WitnessPointState>({ x: 1, y: 1 });
  const [optimisticCells, setOptimisticCells] = useState<SheetCell[] | null>(null);
  const [editingTarget, setEditingTarget] = useState<InlineRowEditTarget | null>(null);
  const [searchingHole, setSearchingHole] = useState<boolean>(false);
  const [composingSequent, setComposingSequent] = useState<boolean>(false);
  const [newTopicPrompt, setNewTopicPrompt] = useState<string>("");
  const [creatingSequent, setCreatingSequent] = useState<boolean>(false);
  const [errorNotice, setErrorNotice] = useState<string>("");

  useEffect(() => {
    document.documentElement.setAttribute("data-theme", darkMode ? "dark" : "light");
  }, [darkMode]);

  const loadSolutionsIfUnlocked = useCallback(
    async (sequentId: string, axis: "balanced" | "clear" | "clever" = solutionAxis) => {
      try {
        const gal = await getSolutions(sequentId, axis);
        setSolutions(gal.unlocked ? gal : null);
      } catch {
        setSolutions(null);
      }
    },
    [solutionAxis],
  );

  const selectSequent = useCallback(
    async (sequentId: string) => {
      setErrorNotice("");
      setEditingTarget(null);
      const [detail, dag] = await Promise.all([
        getSequent(sequentId),
        getSequentDag(sequentId),
      ]);
      setActiveSequent(detail);
      setDagNodes(dag.nodes);
      setActiveStateId(dag.root_state_id);
      setOptimisticCells(null);
      setWitness(sequentId === "disprove_euler_poly" ? { x: 40, y: 0 } : { x: 1, y: 1 });
      if (detail.solved) {
        await loadSolutionsIfUnlocked(sequentId);
      } else {
        setSolutions(null);
      }
    },
    [loadSolutionsIfUnlocked],
  );

  useEffect(() => {
    listSequents()
      .then((items) => {
        setSequents(items);
        if (items.length > 0) {
          void selectSequent(items[0].id);
        }
      })
      .catch((err: unknown) => {
        setErrorNotice(err instanceof Error ? err.message : String(err));
      });
  }, [selectSequent]);

  useEffect(() => {
    if (!activeSequent) return;
    return subscribeSequentDag(activeSequent.id, (payload) => {
      setDagNodes((prev) => (payload.nodes.length >= prev.length ? payload.nodes : prev));
    });
  }, [activeSequent]);

  const nodeById = useMemo(() => {
    const m = new Map<string, ProofNode>();
    for (const n of dagNodes) m.set(n.state_id, n);
    return m;
  }, [dagNodes]);

  const activeNode: ProofNode | null = useMemo(() => {
    if (activeStateId && nodeById.has(activeStateId)) {
      return nodeById.get(activeStateId)!;
    }
    if (dagNodes.length > 0) return dagNodes[0];
    if (activeSequent) {
      return {
        state_id: activeSequent.root_state_id,
        sequent_id: activeSequent.id,
        parent_id: null,
        op: ["@init"],
        visits: 0,
        value_sum: 0,
        children_ids: [],
        sheet: activeSequent.starter_sheet,
        lean_body: activeSequent.starter_lean,
        verification: null,
      };
    }
    return null;
  }, [activeStateId, nodeById, dagNodes, activeSequent]);

  const dispatchDagOp = useCallback(
    async (op: unknown, verifyKernel = true) => {
      if (!activeSequent || !activeNode) return;
      setErrorNotice("");
      try {
        const res = await stepDag({
          sequentId: activeSequent.id,
          parentStateId: activeNode.state_id,
          op,
          verifyKernel,
        });
        setDagNodes(res.nodes);
        setActiveStateId(res.node.state_id);
        setOptimisticCells(null);
        if (res.auto_solved || res.node.verification?.verified) {
          const [freshDetail, freshList] = await Promise.all([
            getSequent(activeSequent.id),
            listSequents(),
          ]);
          setActiveSequent(freshDetail);
          setSequents(freshList);
          await loadSolutionsIfUnlocked(activeSequent.id);
        }
      } catch (err: unknown) {
        setOptimisticCells(null);
        setErrorNotice(err instanceof Error ? err.message : String(err));
      }
    },
    [activeSequent, activeNode, loadSolutionsIfUnlocked],
  );

  const handleCommitCells = useCallback(
    (nextCells: SheetCell[]) => {
      setOptimisticCells(nextCells);
      const cleanPayload = nextCells.map(({ emergeFromId: _e, ...rest }) => rest);
      void dispatchDagOp(["@sheet", cleanPayload]);
    },
    [dispatchDagOp],
  );

  const handleTogglePlot = useCallback(
    (cellIds: string[], nextVal: boolean) => {
      if (!activeNode) return;
      const idSet = new Set(cellIds);
      setOptimisticCells(
        activeNode.sheet.cells.map((c) => (idSet.has(c.id) ? { ...c, plotted: nextVal } : c)),
      );
      void dispatchDagOp(["@plot", cellIds, nextVal], false);
    },
    [activeNode, dispatchDagOp],
  );

  const handleSearchHole = useCallback(
    async (_holeCell: SheetCell) => {
      if (!activeSequent || !activeNode || searchingHole) return;
      setSearchingHole(true);
      setErrorNotice("");
      try {
        const res = await expandHoleBranches({
          sequentId: activeSequent.id,
          stateId: activeNode.state_id,
          rollouts: 2,
        });
        setDagNodes(res.nodes);
        if (res.winning_state_id) {
          setActiveStateId(res.winning_state_id);
          await loadSolutionsIfUnlocked(activeSequent.id, solutionAxis);
          listSequents()
            .then((fresh) => setSequents(fresh))
            .catch(() => {});
        } else if (res.explored_state_ids.length > 0) {
          setActiveStateId(res.explored_state_ids[0]);
        }
      } catch (err: unknown) {
        setErrorNotice(err instanceof Error ? err.message : String(err));
      } finally {
        setSearchingHole(false);
      }
    },
    [activeSequent, activeNode, searchingHole],
  );

  const handleProbeEditRow = useCallback(
    async (
      target: InlineRowEditTarget,
      rawText: string,
      curDepth: number,
      signal: AbortSignal,
    ): Promise<Omit<LiveRowProbeFeedback, "busy"> | null> => {
      if (!activeSequent || !activeNode) return null;
      const curCells = activeNode.sheet.cells;
      const existingCell =
        target.mode === "edit" && target.cellId
          ? curCells.find((c) => c.id === target.cellId) ?? null
          : null;
      const inScopeLabels = new Set(curCells.map((c) => c.label).filter(Boolean));
      const parsed = parseInlineLineInput(rawText, curDepth, existingCell, inScopeLabels);
      if (parsed.rawLean) return null;

      let focusId = target.cellId || "probe_draft";
      let draftCells: SheetCell[];

      if (target.mode === "edit" && target.cellId) {
        draftCells = curCells.map((c) =>
          c.id === target.cellId
            ? {
                ...c,
                depth: parsed.depth ?? curDepth,
                role: parsed.role ?? c.role,
                label: parsed.label ?? c.label,
                formula: parsed.formula || c.formula,
                rule: parsed.rule ?? c.rule,
                refs: parsed.refs ?? c.refs,
                tactic: parsed.tactic ?? c.tactic,
              }
            : c,
        );
      } else if (parsed.role === "goal" && !parsed.formula) {
        const openGoal = curCells.find((c) => isCellOpenHole(c));
        if (!openGoal) return null;
        focusId = openGoal.id;
        draftCells = curCells.map((c) =>
          c.id === openGoal.id
            ? {
                ...c,
                rule: parsed.rule ?? "Have",
                refs: parsed.refs ?? [],
                tactic: parsed.tactic ?? "",
              }
            : c,
        );
      } else {
        const tempCell: SheetCell = {
          id: focusId,
          depth: parsed.depth ?? curDepth,
          role: parsed.role ?? "claim",
          label: parsed.label || `h_draft`,
          formula: parsed.formula ?? "",
          math_json: "Nothing",
          latex: "",
          rule: parsed.rule ?? "?",
          refs: parsed.refs ?? [],
          tactic: parsed.tactic ?? "sorry",
          plotted: false,
          plot_color: "",
          domain: null,
          hole_kind: "empty_hole",
          lattice: "indeterminate",
          lattice_label: "Indeterminate",
          proved_bit: false,
          refuted_bit: false,
          witness: null,
          counterexample: null,
          vacuous_hypotheses: false,
          scope_error: "",
          diagnostic: "",
          reflection_note: "",
        };
        const goalIdx = curCells.findIndex((c) => isCellOpenHole(c));
        draftCells =
          goalIdx >= 0
            ? [...curCells.slice(0, goalIdx), tempCell, ...curCells.slice(goalIdx)]
            : [...curCells, tempCell];
      }

      const symbolQuery = extractTrailingSymbolQuery(rawText);

      const res = await probeRowDraft(
        {
          sequentId: activeSequent.id,
          sheet: { ...activeNode.sheet, cells: draftCells },
          focusCellId: focusId,
          symbolQuery,
        },
        signal,
      );
      const fc = res.focus_cell;
      const cellDiag =
        fc?.diagnostic ||
        fc?.scope_error ||
        res.verification.diagnostics.find(
          (d) => d.severity === "error" && d.fitch_line_id === focusId,
        )?.message ||
        "";
      return {
        lattice: fc?.lattice,
        diagnostic: cellDiag,
        counterexample: fc?.counterexample ?? null,
        goals: res.verification.proof_state?.goals ?? [],
        tryThis: res.verification.try_this ?? [],
        symbols: res.symbols ?? [],
      };
    },
    [activeSequent, activeNode],
  );

  const handleCommitEditRow = useCallback(
    (target: InlineRowEditTarget, rawText: string, finalDepth: number) => {
      if (!activeNode) return;
      const trimmed = rawText.trim();
      setEditingTarget(null);
      if (!trimmed) return;

      const curCells = activeNode.sheet.cells;
      const existingCell =
        target.mode === "edit" && target.cellId
          ? curCells.find((c) => c.id === target.cellId) ?? null
          : null;
      const inScopeLabels = new Set(curCells.map((c) => c.label).filter(Boolean));
      const parsed = parseInlineLineInput(trimmed, finalDepth, existingCell, inScopeLabels);
      if (parsed.rawLean) {
        void dispatchDagOp(["@lean", parsed.rawLean]);
        return;
      }

      if (target.mode === "edit" && target.cellId && existingCell) {
        void dispatchDagOp([
          "@edit",
          target.cellId,
          {
            depth: parsed.depth ?? existingCell.depth,
            role: parsed.role ?? existingCell.role,
            label: parsed.label ?? existingCell.label,
            formula: parsed.formula || existingCell.formula,
            rule: parsed.rule ?? existingCell.rule,
            refs: parsed.refs ?? existingCell.refs,
            tactic: parsed.tactic ?? existingCell.tactic,
          },
        ]);
        return;
      }

      const openGoal = curCells.find((c) => isCellOpenHole(c));
      if (
        openGoal &&
        ((parsed.role === "goal" && !parsed.formula) ||
          (parsed.formula === openGoal.formula && parsed.rule && parsed.rule !== "?"))
      ) {
        void dispatchDagOp([
          "@edit",
          openGoal.id,
          {
            rule: parsed.rule ?? "Have",
            refs: parsed.refs ?? [],
            tactic: parsed.tactic ?? "",
          },
        ]);
        return;
      }

      const nextIdx = curCells.filter((c) => c.role !== "domain").length;
      const goalIdx = curCells.findIndex((c) => isCellOpenHole(c));

      // Opening a subordinate Fitch bar (`assume h : A`): peel `⊢ A → B` into `| h : A` + `| ⊢ B`
      // (or `⊢ ¬A` into `| h : A` + `| ⊢ False`), matching `computeRootConnectiveAction`!
      if (parsed.role === "hypothesis" && goalIdx >= 0) {
        const gCell = curCells[goalIdx];
        const gu = unwrapMathJson(gCell.math_json);
        const subDepth = Math.max(1, parsed.depth ?? gCell.depth + 1);
        const hypCell: Partial<SheetCell> = {
          id: `h${curCells.length + 1}`,
          depth: subDepth,
          role: "hypothesis",
          label: parsed.label || `h${nextIdx}`,
          formula: parsed.formula ?? "",
          rule: "Hypothesis",
          refs: [],
          tactic: "",
          plotted: true,
        };
        const parsedFormulaAst = parseFormulaToMathJson(parsed.formula ?? "");
        if (Array.isArray(gu) && unwrapMathJson(gu[0]) === "Implies" && gu.length === 3) {
          if (mathJsonEquals(parsedFormulaAst, gu[1])) {
            const peeledGoal: SheetCell = {
              ...gCell,
              depth: subDepth,
              formula: mathJsonToFormula(gu[2]),
              math_json: gu[2],
              rule: "?",
              tactic: "sorry",
            };
            void dispatchDagOp([
              "@sheet",
              [...curCells.slice(0, goalIdx), hypCell, peeledGoal, ...curCells.slice(goalIdx + 1)],
            ]);
            return;
          }
        }
        if (Array.isArray(gu) && unwrapMathJson(gu[0]) === "Not" && gu.length === 2) {
          if (mathJsonEquals(parsedFormulaAst, gu[1])) {
            const botGoal: SheetCell = {
              ...gCell,
              depth: subDepth,
              formula: "False",
              math_json: "False",
              rule: "?",
              tactic: "sorry",
            };
            void dispatchDagOp([
              "@sheet",
              [...curCells.slice(0, goalIdx), hypCell, botGoal, ...curCells.slice(goalIdx + 1)],
            ]);
            return;
          }
        }
      }

      const newCell: Partial<SheetCell> = {
        id: `c${curCells.length + 1}`,
        depth: parsed.depth ?? finalDepth,
        role: parsed.role ?? "claim",
        label: parsed.label || `h${nextIdx}`,
        formula: parsed.formula ?? "",
        rule: parsed.rule ?? "?",
        refs: parsed.refs ?? [],
        tactic: parsed.tactic ?? "sorry",
        plotted: true,
      };
      const updated =
        goalIdx >= 0
          ? [...curCells.slice(0, goalIdx), newCell, ...curCells.slice(goalIdx)]
          : [...curCells, newCell];
      void dispatchDagOp(["@sheet", updated]);
    },
    [activeNode, dispatchDagOp],
  );

  const theoriesMap = useMemo(() => {
    const m = new Map<string, SequentSummary[]>();
    for (const s of sequents) {
      const list = m.get(s.theory) ?? [];
      list.push(s);
      m.set(s.theory, list);
    }
    return m;
  }, [sequents]);

  const parentNode = activeNode?.parent_id ? nodeById.get(activeNode.parent_id) ?? null : null;
  const siblingIds = parentNode ? parentNode.children_ids.filter((id) => nodeById.has(id)) : [];
  const childIds = activeNode ? activeNode.children_ids.filter((id) => nodeById.has(id)) : [];

  const counterexampleCells = useMemo(
    () =>
      (activeNode?.sheet.cells ?? []).filter(
        (c) =>
          c.role !== "domain" &&
          c.role !== "hypothesis" &&
          Boolean(c.counterexample) &&
          Object.keys(c.counterexample ?? {}).length > 0,
      ),
    [activeNode],
  );
  const erroneousCells = useMemo(
    () =>
      (activeNode?.sheet.cells ?? []).filter(
        (c) => c.hole_kind === "error_hole" && (c.diagnostic || c.scope_error),
      ),
    [activeNode],
  );
  const openGoals = activeNode?.verification?.proof_state?.goals ?? [];
  const activeRules = activeNode?.sheet.rules ?? [];

  return (
    <div className="manuscript-shell">
      {/* Left Table-of-Contents Index */}
      <nav className="toc-column" aria-label="Theories and Sequents">
        <div className="brand-row">
          <h2 className="brand-title">MathWars</h2>
          <button
            type="button"
            className="theme-link"
            onClick={() => setDarkMode((d) => !d)}
            title="Toggle light / dark manuscript"
          >
            {darkMode ? "☀" : "☾"}
          </button>
        </div>

        {Array.from(theoriesMap.entries()).map(([theory, items]) => (
          <div key={theory}>
            <div className="theory-heading">{theory}</div>
            {items.map((seq) => (
              <button
                key={seq.id}
                type="button"
                className={`sequent-link ${activeSequent?.id === seq.id ? "active" : ""}`}
                onClick={() => void selectSequent(seq.id)}
              >
                <span className="sequent-qedsym">{seq.solved ? "∎" : "·"}</span>
                <span>{seq.title}</span>
              </button>
            ))}
          </div>
        ))}

        <div style={{ marginTop: "1.6rem" }}>
          {!composingSequent ? (
            <button
              type="button"
              className="quiet-action"
              onClick={() => setComposingSequent(true)}
            >
              + New sequent
            </button>
          ) : (
            <div style={{ marginTop: "0.4rem" }}>
              <input
                className="inline-editor-input"
                value={newTopicPrompt}
                onChange={(e) => setNewTopicPrompt(e.target.value)}
                placeholder="Conjecture or topic…"
                autoFocus
                onKeyDown={(e) => {
                  if (e.key === "Escape") setComposingSequent(false);
                  if (e.key === "Enter" && newTopicPrompt.trim() && !creatingSequent) {
                    setCreatingSequent(true);
                    generateSequent(newTopicPrompt.trim())
                      .then(async (created) => {
                        const fresh = await listSequents();
                        setSequents(fresh);
                        setNewTopicPrompt("");
                        setComposingSequent(false);
                        await selectSequent(created.id);
                      })
                      .catch((err: unknown) =>
                        setErrorNotice(err instanceof Error ? err.message : String(err)),
                      )
                      .finally(() => setCreatingSequent(false));
                  }
                }}
              />
              <div style={{ display: "flex", gap: "0.6rem", marginTop: "0.3rem" }}>
                <button
                  type="button"
                  className="quiet-action"
                  disabled={creatingSequent || !newTopicPrompt.trim()}
                  onClick={() => {
                    if (!newTopicPrompt.trim()) return;
                    setCreatingSequent(true);
                    generateSequent(newTopicPrompt.trim())
                      .then(async (created) => {
                        const fresh = await listSequents();
                        setSequents(fresh);
                        setNewTopicPrompt("");
                        setComposingSequent(false);
                        await selectSequent(created.id);
                      })
                      .catch((err: unknown) =>
                        setErrorNotice(err instanceof Error ? err.message : String(err)),
                      )
                      .finally(() => setCreatingSequent(false));
                  }}
                >
                  {creatingSequent ? "Formalizing…" : "Create"}
                </button>
                <button
                  type="button"
                  className="quiet-action"
                  onClick={() => setComposingSequent(false)}
                >
                  Cancel
                </button>
              </div>
            </div>
          )}
        </div>
      </nav>

      {/* Center Fitch Derivation Manuscript */}
      <main className="derivation-column">
        {activeSequent && activeNode && (
          <>
            <header className="sequent-header">
              <h1>{activeSequent.title}</h1>
              <p className="sequent-statement">{activeSequent.prompt}</p>
              <div
                style={{
                  display: "flex",
                  alignItems: "baseline",
                  justifyContent: "space-between",
                  gap: "1rem",
                  flexWrap: "wrap",
                }}
              >
                <div
                  className="sequent-judgment-line"
                  dangerouslySetInnerHTML={{
                    __html: renderKatexInline(
                      activeSequent.signature_latex || activeSequent.theorem_signature,
                    ),
                  }}
                />
                <span style={{ fontSize: "0.84rem", color: "var(--ink-muted)" }}>
                  Tier {activeSequent.tier} · {activeSequent.solution_count ?? 0} solutions ·{" "}
                  {activeSequent.solve_count ?? 0} solvers
                </span>
              </div>
            </header>

            {(parentNode || siblingIds.length > 1 || childIds.length > 0) && (
              <div
                style={{
                  display: "flex",
                  alignItems: "baseline",
                  gap: "1rem",
                  marginBottom: "0.6rem",
                }}
              >
                {parentNode && (
                  <button
                    type="button"
                    className="quiet-action"
                    onClick={() => setActiveStateId(parentNode.state_id)}
                  >
                    ↶ undo
                  </button>
                )}
                {siblingIds.length > 1 && (
                  <span style={{ fontSize: "0.88rem", color: "var(--ink-muted)" }}>
                    variation{" "}
                    {siblingIds.map((sid, idx) => (
                      <button
                        key={sid}
                        type="button"
                        className="quiet-action"
                        style={{
                          fontWeight: sid === activeNode.state_id ? 700 : 400,
                          fontStyle: "normal",
                        }}
                        onClick={() => setActiveStateId(sid)}
                      >
                        {idx + 1}
                      </button>
                    ))}
                  </span>
                )}
                {childIds.length > 0 && (
                  <button
                    type="button"
                    className="quiet-action"
                    onClick={() => setActiveStateId(childIds[0])}
                  >
                    ↷ redo ({childIds.length})
                  </button>
                )}
              </div>
            )}

            <StageErrorBoundary resetKey={`${activeSequent.id}:${activeNode.state_id}`}>
              <FitchStage
                key={activeSequent.id}
                cells={optimisticCells ?? activeNode.sheet.cells}
                diagnostics={activeNode.verification?.diagnostics ?? []}
                darkMode={darkMode}
                searchingHole={searchingHole}
                probedWitness={witness}
                editingTarget={editingTarget}
                onStartEditRow={setEditingTarget}
                onProbeEditRow={handleProbeEditRow}
                onCommitEditRow={handleCommitEditRow}
                onTogglePlot={handleTogglePlot}
                onCommitCells={handleCommitCells}
                onSearchHole={(cell) => void handleSearchHole(cell)}
              />
            </StageErrorBoundary>

            {!editingTarget && (
              <div style={{ marginTop: "0.35rem", display: "flex", gap: "1.15rem", alignItems: "baseline" }}>
                <button
                  type="button"
                  className="quiet-action"
                  onClick={() => {
                    const openGoal = activeNode.sheet.cells.find((c) => isCellOpenHole(c));
                    setEditingTarget({
                      cellId: "",
                      mode: "append",
                      depth: openGoal ? openGoal.depth : 0,
                      initialText: "",
                      placeholder:
                        "claim or tactic (e.g. h1 : 0 <= (a - b)^2,  0 <= (a - b)^2 [exact ...],  or omega)",
                    });
                  }}
                >
                  + add step
                </button>
                <button
                  type="button"
                  className="quiet-action"
                  onClick={() => {
                    const cellsNow = optimisticCells ?? activeNode.sheet.cells;
                    const goalIdx = cellsNow.findIndex((c) => isCellOpenHole(c));
                    if (goalIdx >= 0) {
                      const gu = unwrapMathJson(cellsNow[goalIdx].math_json);
                      if (
                        Array.isArray(gu) &&
                        (unwrapMathJson(gu[0]) === "Implies" || unwrapMathJson(gu[0]) === "Not")
                      ) {
                        const act = computeRootConnectiveAction(cellsNow, goalIdx, witness);
                        if (act) {
                          handleCommitCells(act.nextCells);
                          return;
                        }
                      }
                    }
                    const openGoal = goalIdx >= 0 ? cellsNow[goalIdx] : undefined;
                    const nextDepth = Math.min(5, (openGoal ? openGoal.depth : 0) + 1);
                    setEditingTarget({
                      cellId: "",
                      mode: "append",
                      depth: nextDepth,
                      initialText: "assume h : ",
                      placeholder: "assume h : P  (opens subordinate Fitch bar)",
                    });
                  }}
                >
                  + assume
                </button>
                {(() => {
                  const cellsNow = optimisticCells ?? activeNode.sheet.cells;
                  const natDom = cellsNow.find(
                    (c) => c.role === "domain" && c.domain?.sort === "NaturalNumbers",
                  );
                  const hasOpenAt0 = cellsNow.some((c) => isCellOpenHole(c) && c.depth === 0);
                  if (!natDom?.domain?.var || !hasOpenAt0) return null;
                  const vName = natDom.domain.var;
                  return (
                    <button
                      type="button"
                      className="quiet-action"
                      onClick={() => {
                        const act = computeInductionAction(cellsNow, vName);
                        if (act) handleCommitCells(act.nextCells);
                      }}
                    >
                      + induct {vName}
                    </button>
                  );
                })()}
                {activeNode.sheet.cells.some((c) => isCellOpenHole(c)) && (
                  <button
                    type="button"
                    className="quiet-action"
                    disabled={searchingHole}
                    onClick={() => {
                      const openHole = activeNode.sheet.cells.find((c) => isCellOpenHole(c));
                      if (openHole) void handleSearchHole(openHole);
                    }}
                  >
                    {searchingHole ? "searching…" : "auto-step"}
                  </button>
                )}
              </div>
            )}

            {errorNotice && (
              <p style={{ color: "var(--ink-refuted)", fontSize: "0.92rem" }}>{errorNotice}</p>
            )}

            {solutions && solutions.unlocked && (
              <section className="solutions-section">
                <div className="solutions-header">
                  <h2>Solutions</h2>
                  <div className="axis-switcher">
                    {(["balanced", "clear", "clever"] as const).map((ax) => (
                      <button
                        key={ax}
                        type="button"
                        className="quiet-action"
                        style={{
                          fontWeight: solutionAxis === ax ? 600 : 400,
                          color: solutionAxis === ax ? "var(--ink)" : undefined,
                        }}
                        onClick={() => {
                          setSolutionAxis(ax);
                          void loadSolutionsIfUnlocked(activeSequent.id, ax);
                        }}
                      >
                        {ax}
                      </button>
                    ))}
                  </div>
                </div>

                {solutions.solutions.map((sol) => (
                  <article key={sol.id} className="solution-entry">
                    <div className="solution-meta">
                      <span>
                        {sol.author_label || "Anonymous"}
                        {sol.solver_count > 1 ? ` · ${sol.solver_count} derivations` : ""}
                        {sol.metrics.constructive ? " · constructive" : " · classical"}
                      </span>
                      <span style={{ display: "flex", gap: "0.75rem" }}>
                        <button
                          type="button"
                          className="quiet-action"
                          onClick={async () => {
                            await voteSolution(sol.id, "clear");
                            await loadSolutionsIfUnlocked(activeSequent.id, solutionAxis);
                          }}
                        >
                          Clear ({(sol.matched_ratings?.clear ?? 0).toFixed(2)})
                        </button>
                        <button
                          type="button"
                          className="quiet-action"
                          onClick={async () => {
                            await voteSolution(sol.id, "clever");
                            await loadSolutionsIfUnlocked(activeSequent.id, solutionAxis);
                          }}
                        >
                          Clever ({(sol.matched_ratings?.clever ?? 0).toFixed(2)})
                        </button>
                      </span>
                    </div>
                    {sol.sheet?.cells && sol.sheet.cells.length > 0 ? (
                      <div style={{ margin: "0.45rem 0 0.2rem" }}>
                        <FitchStage
                          cells={sol.sheet.cells}
                          diagnostics={[]}
                          darkMode={darkMode}
                          readOnly
                          searchingHole={false}
                          probedWitness={witness}
                          editingTarget={null}
                          onStartEditRow={() => {}}
                          onCommitEditRow={() => {}}
                          onTogglePlot={() => {}}
                          onCommitCells={() => {}}
                          onSearchHole={() => {}}
                        />
                        <details style={{ marginTop: "0.2rem", fontSize: "0.84rem", color: "var(--ink-muted)" }}>
                          <summary style={{ cursor: "pointer" }}>Lean 4 source</summary>
                          <pre className="solution-pre" style={{ marginTop: "0.3rem" }}>
                            {sol.lean_body}
                          </pre>
                        </details>
                      </div>
                    ) : (
                      <pre className="solution-pre">
                        {sol.sheet?.fitch_text || sol.lean_body}
                      </pre>
                    )}
                    {sol.commentary && (
                      <p style={{ margin: "0.3rem 0 0", fontSize: "0.9rem", fontStyle: "italic" }}>
                        {sol.commentary}
                      </p>
                    )}
                  </article>
                ))}
              </section>
            )}
          </>
        )}
      </main>

      {/* Right Tufte Margin Column: Linked Domain/Truth-World Probe + Rules + Obligations */}
      <aside className="margin-column">
        {activeSequent && activeNode && (
          <>
            <StageErrorBoundary resetKey={`fig:${activeSequent.id}:${activeNode.state_id}`}>
              <DomainFigure
                key={activeSequent.id}
                sheet={{
                  ...activeNode.sheet,
                  cells: optimisticCells ?? activeNode.sheet.cells,
                }}
                fallbackExpression={activeSequent.repl_expression}
                witness={witness}
                onWitnessChange={setWitness}
                darkMode={darkMode}
              />
            </StageErrorBoundary>

            {activeNode.verification?.verified && (
              <div className="margin-section">
                <div className="margin-label">Derivation Verified</div>
                <div style={{ color: "var(--ink-proved)" }}>
                  ∎ {activeNode.verification.constructive ? "Constructive" : "Classical"} proof
                  verified in Lean 4 ({activeNode.verification.elapsed_ms} ms).
                </div>
              </div>
            )}

            {erroneousCells.map((c) => (
              <div key={c.id} className="margin-section">
                <div className="margin-label">Error Hole ({c.label || c.id})</div>
                <div style={{ color: "var(--ink-refuted)" }}>
                  {c.diagnostic || c.scope_error}
                </div>
              </div>
            ))}

            {counterexampleCells.map((c) => (
              <div key={c.id} className="margin-section">
                <div className="margin-label">
                  Counterexample ({c.label || c.id})
                </div>
                <div style={{ color: "var(--ink-refuted)" }}>
                  Fails at{" "}
                  {Object.entries(c.counterexample ?? {})
                    .map(([k, v]) => `${k} = ${v}`)
                    .join(", ")}
                  {c.witness ? (
                    <span style={{ color: "var(--ink-muted)" }}>
                      {" "}
                      (holds at{" "}
                      {Object.entries(c.witness)
                        .map(([k, v]) => `${k} = ${v}`)
                        .join(", ")}
                      ).
                    </span>
                  ) : (
                    <>
                      .{" "}
                      <button
                        type="button"
                        className="quiet-action"
                        style={{ color: "var(--ink-refuted)", textDecoration: "underline" }}
                        onClick={() => void dispatchDagOp(["@negate", c.id])}
                      >
                        negate claim
                      </button>
                    </>
                  )}
                </div>
              </div>
            ))}

            {activeRules.length > 0 && !activeNode.verification?.verified && (
              <div className="margin-section">
                <div className="margin-label">Theory & Subproof Rules</div>
                {activeRules.map((rule) => {
                  const apps = computeRuleApplications(
                    optimisticCells ?? activeNode.sheet.cells,
                    rule,
                  );
                  return (
                    <div key={rule.id} style={{ marginBottom: "0.45rem" }}>
                      <div
                        style={{
                          fontFamily: "var(--font-math)",
                          color: rule.from_subproof ? "var(--ink-proved)" : "var(--ink)",
                          fontSize: "0.94rem",
                        }}
                      >
                        {rule.from_subproof ? `§ ${rule.label}` : rule.label}
                      </div>
                      {apps.length > 0 && (
                        <div style={{ display: "flex", flexWrap: "wrap", gap: "0.35rem" }}>
                          {apps.slice(0, 3).map((app, i) => (
                            <button
                              key={i}
                              type="button"
                              className="quiet-action"
                              style={{ fontSize: "0.82rem", padding: "0.1rem 0.3rem" }}
                              onClick={() => handleCommitCells(app.nextCells)}
                            >
                              + {app.label}
                            </button>
                          ))}
                        </div>
                      )}
                    </div>
                  );
                })}
              </div>
            )}

            {openGoals.length > 0 && (
              <div className="margin-section">
                <div className="margin-label">Indeterminate Holes ({openGoals.length})</div>
                {openGoals.map((g, idx) => (
                  <div
                    key={idx}
                    style={{
                      fontFamily: "var(--font-math)",
                      color: "var(--ink)",
                      marginBottom: "0.45rem",
                    }}
                  >
                    {g.userName ? (
                      <em style={{ color: "var(--ink-muted)" }}>{g.userName}: </em>
                    ) : null}
                    ⊢ {g.target}
                  </div>
                ))}
              </div>
            )}

            {activeSequent.hints.length > 0 && !activeNode.verification?.verified && (
              <div className="margin-section">
                <div className="margin-label">Notes</div>
                {activeSequent.hints.map((hint, idx) => (
                  <div
                    key={idx}
                    style={{
                      fontSize: "0.86rem",
                      color: "var(--ink-muted)",
                      marginBottom: "0.35rem",
                    }}
                  >
                    {hint}
                  </div>
                ))}
              </div>
            )}
          </>
        )}
      </aside>
    </div>
  );
}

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
  FitchStage,
  type InlineRowEditTarget,
  type LiveRowProbeFeedback,
} from "./FitchStage";
import { computeRuleApplications, isCellOpenHole } from "./mathEngine";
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

function theoremSignatureToLatex(sig: string): string {
  return sig
    .replace(/\{([^}]+)\}/g, (_m, inner: string) => {
      const spaced = inner.trim().replace(/\s+/g, "\\,");
      return `\\{${spaced}\\}\\;`;
    })
    .replace(/\(([A-Za-z0-9_'\s]+)\s*:/g, (_m, vars: string) => {
      const spaced = vars.trim().replace(/\s+/g, "\\,");
      return `(${spaced} :`;
    })
    .replace(/∀\s+([A-Za-z0-9_'\s]+)\s*:/g, (_m, vars: string) => {
      const spaced = vars.trim().replace(/\s+/g, "\\,");
      return `∀ ${spaced} :`;
    })
    .replace(/\)\s*\(/g, ")\\;(")
    .replace(/\)\s*:/g, ") \\vdash ")
    .replace(/^\s*:\s*/, "\\vdash ")
    .replace(/\bProp\b/g, "\\mathrm{Prop}")
    .replace(/\bNat\b/g, "\\mathbb{N}")
    .replace(/\bInt\b/g, "\\mathbb{Z}")
    .replace(/\bRat\b/g, "\\mathbb{Q}")
    .replace(/\bReal\b/g, "\\mathbb{R}")
    .replace(/MathWars\.([A-Za-z0-9_]+)/g, "\\mathrm{$1}")
    .replace(/∀/g, "\\forall ")
    .replace(/∃/g, "\\exists ")
    .replace(/→/g, "\\to ")
    .replace(/↔/g, "\\leftrightarrow ")
    .replace(/∧/g, "\\land ")
    .replace(/∨/g, "\\lor ")
    .replace(/¬/g, "\\neg ")
    .replace(/≤/g, "\\le ")
    .replace(/≥/g, "\\ge ")
    .replace(/≠/g, "\\ne ")
    .replace(/∣/g, "\\mid ")
    .replace(/\*/g, "\\cdot ");
}

function parseInlineLineInput(
  raw: string,
  defaultDepth: number,
): Partial<SheetCell> & { rawLean?: string } {
  const trimmed = raw.trim();
  if (
    trimmed.startsWith("induction ") ||
    trimmed.startsWith("rcases ") ||
    trimmed.startsWith("by_cases ") ||
    trimmed.startsWith("refine ") ||
    trimmed.includes("\n")
  ) {
    return { rawLean: trimmed };
  }
  const mAssume = trimmed.match(/^(?:assume|hyp)\s+(?:([A-Za-z_][A-Za-z0-9_']*)\s*:\s*)?(.+)$/i);
  if (mAssume) {
    return {
      depth: Math.max(1, defaultDepth),
      role: "hypothesis",
      label: mAssume[1] ?? "",
      formula: mAssume[2].trim(),
      rule: "Hypothesis",
    };
  }
  let body = trimmed;
  let rule = "Have";
  let refs: string[] = [];
  let tactic = "";
  const mCite = trimmed.match(/^(.+?)\s*\[([^\]]*)\]?\s*$/);
  if (mCite) {
    body = mCite[1].trim();
    const cite = mCite[2].trim();
    if (cite.includes(":")) {
      const [r, t] = cite.split(":", 2);
      rule = r.trim() || "Have";
      tactic = t.trim();
    } else {
      const parts = cite.split(/\s+/);
      rule = parts[0] || "Have";
      if (parts.length > 1) {
        refs = parts
          .slice(1)
          .join(" ")
          .split(",")
          .map((s) => s.trim())
          .filter(Boolean);
      }
    }
  }

  const mLet = body.match(/^([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*(.+)$/);
  if (mLet) {
    return {
      depth: defaultDepth,
      role: "let",
      label: mLet[1],
      formula: mLet[2].trim(),
      rule: "Let",
      tactic: tactic || "rfl",
    };
  }
  const mClaim = body.match(/^([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.+)$/);
  if (mClaim) {
    return {
      depth: defaultDepth,
      role: "claim",
      label: mClaim[1],
      formula: mClaim[2].trim(),
      rule,
      refs,
      tactic,
    };
  }
  return {
    depth: defaultDepth,
    role: "claim",
    label: "",
    formula: body,
    rule,
    refs,
    tactic,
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
          setActiveSequent((prev) => (prev ? { ...prev, solved: true } : prev));
          setSequents((prev) =>
            prev.map((s) => (s.id === activeSequent.id ? { ...s, solved: true } : s)),
          );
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
      const parsed = parseInlineLineInput(rawText, curDepth);
      if (parsed.rawLean) return null;

      const curCells = activeNode.sheet.cells;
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
                formula: parsed.formula ?? c.formula,
                rule: parsed.rule ?? c.rule,
                refs: parsed.refs ?? c.refs,
                tactic: parsed.tactic ?? c.tactic,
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
          rule: parsed.rule ?? "Have",
          refs: parsed.refs ?? [],
          tactic: parsed.tactic ?? "",
          plotted: false,
          plot_color: "",
          domain: null,
          hole_kind: "filled",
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

      const symMatch = rawText.match(/(?:MathWars\.([A-Za-z0-9_']*)|(int_[A-Za-z0-9_']*)|(nat_[A-Za-z0-9_']*))$/);
      const symbolQuery = symMatch ? (symMatch[1] ?? symMatch[2] ?? symMatch[3] ?? "int_") : "";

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

      const parsed = parseInlineLineInput(trimmed, finalDepth);
      if (parsed.rawLean) {
        void dispatchDagOp(["@lean", parsed.rawLean]);
        return;
      }

      if (target.mode === "edit" && target.cellId) {
        void dispatchDagOp([
          "@edit",
          target.cellId,
          {
            depth: parsed.depth,
            role: parsed.role,
            label: parsed.label,
            formula: parsed.formula,
            rule: parsed.rule,
            refs: parsed.refs,
            tactic: parsed.tactic,
          },
        ]);
        return;
      }

      const curCells = activeNode.sheet.cells;
      const openGoal = curCells.find((c) => isCellOpenHole(c));
      if (openGoal && parsed.formula === openGoal.formula && parsed.rule && parsed.rule !== "?") {
        void dispatchDagOp([
          "@edit",
          openGoal.id,
          {
            rule: parsed.rule,
            refs: parsed.refs ?? [],
            tactic: parsed.tactic ?? "",
          },
        ]);
        return;
      }

      const newCell: Partial<SheetCell> = {
        id: `c${curCells.length + 1}`,
        depth: parsed.depth ?? finalDepth,
        role: parsed.role ?? "claim",
        label: parsed.label || `h${curCells.length}`,
        formula: parsed.formula ?? "",
        rule: parsed.rule ?? "Have",
        refs: parsed.refs ?? [],
        tactic: parsed.tactic ?? "",
        plotted: true,
      };
      const goalIdx = curCells.findIndex((c) => isCellOpenHole(c));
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
                className="sequent-judgment-line"
                dangerouslySetInnerHTML={{
                  __html: renderKatexInline(
                    theoremSignatureToLatex(activeSequent.theorem_signature),
                  ),
                }}
              />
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

            {!editingTarget && (
              <div style={{ marginTop: "0.35rem" }}>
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
                    });
                  }}
                >
                  + add step
                </button>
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
                    <pre className="solution-pre">
                      {sol.sheet?.fitch_text || sol.lean_body}
                    </pre>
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
          </>
        )}
      </aside>
    </div>
  );
}

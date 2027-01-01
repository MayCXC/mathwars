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
  stepDag,
  voteSolution,
} from "./api";
import { DomainFigure, type WitnessPointState } from "./DomainFigure";
import { FitchStage } from "./FitchStage";
import { isCellOpenHole } from "./mathEngine";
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

interface InlineDraft {
  mode: "edit" | "append";
  cellId?: string;
  depth: number;
  text: string;
}

function parseInlineLineInput(raw: string, defaultDepth: number): Partial<SheetCell> & { rawLean?: string } {
  const trimmed = raw.trim();
  // Raw Lean multi-line or induction/rcases tactic block
  if (
    trimmed.startsWith("induction ") ||
    trimmed.startsWith("rcases ") ||
    trimmed.startsWith("by_cases ") ||
    trimmed.startsWith("refine ") ||
    trimmed.includes("\n")
  ) {
    return { rawLean: trimmed };
  }
  // `assume h : P` -> subordinate hypothesis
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
  // Optional `[Rule ref1, ref2]` suffix
  let body = trimmed;
  let rule = "Have";
  let refs: string[] = [];
  let tactic = "";
  const mCite = trimmed.match(/^(.+?)\s*\[([^\]]+)\]\s*$/);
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

  // Optional `label : formula` or `label := expr`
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
  const [darkMode, setDarkMode] = useState<boolean>(() =>
    typeof window !== "undefined" && window.matchMedia?.("(prefers-color-scheme: dark)").matches,
  );
  const [sequents, setSequents] = useState<SequentSummary[]>([]);
  const [activeSequent, setActiveSequent] = useState<SequentDetail | null>(null);
  const [dagNodes, setDagNodes] = useState<ProofNode[]>([]);
  const [activeStateId, setActiveStateId] = useState<string>("");
  const [solutions, setSolutions] = useState<SolutionsResponse | null>(null);
  const [solutionAxis, setSolutionAxis] = useState<"balanced" | "clear" | "clever">("balanced");
  const [witness, setWitness] = useState<WitnessPointState>({ x: 1, y: 1 });
  const [optimisticCells, setOptimisticCells] = useState<SheetCell[] | null>(null);
  const [inlineDraft, setInlineDraft] = useState<InlineDraft | null>(null);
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
      setInlineDraft(null);
      const [detail, dag] = await Promise.all([
        getSequent(sequentId),
        getSequentDag(sequentId),
      ]);
      setActiveSequent(detail);
      setDagNodes(dag.nodes);
      setActiveStateId(dag.root_state_id);
      setOptimisticCells(null);
      setWitness({ x: 1, y: 1 });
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
    async (op: unknown) => {
      if (!activeSequent || !activeNode) return;
      setErrorNotice("");
      try {
        const res = await stepDag({
          sequentId: activeSequent.id,
          parentStateId: activeNode.state_id,
          op,
          verifyKernel: true,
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
      const nonHeader = nextCells.filter(
        (c) => !(c.depth === 0 && (c.role === "domain" || c.role === "hypothesis")),
      );
      void dispatchDagOp(["@sheet", nonHeader]);
    },
    [dispatchDagOp],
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

  const submitInlineDraft = useCallback(() => {
    if (!inlineDraft || !activeNode) return;
    const raw = inlineDraft.text.trim();
    if (!raw) {
      setInlineDraft(null);
      return;
    }
    const parsed = parseInlineLineInput(raw, inlineDraft.depth);
    setInlineDraft(null);

    if (parsed.rawLean) {
      void dispatchDagOp(["@lean", parsed.rawLean]);
      return;
    }

    if (inlineDraft.mode === "edit" && inlineDraft.cellId) {
      void dispatchDagOp([
        "@edit",
        inlineDraft.cellId,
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

    // Insert before the trailing open goal hole if one exists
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
      depth: parsed.depth ?? 0,
      role: parsed.role ?? "claim",
      label: parsed.label || `h${curCells.length}`,
      formula: parsed.formula ?? "",
      rule: parsed.rule ?? "Have",
      refs: parsed.refs ?? [],
      tactic: parsed.tactic ?? "",
    };
    const nonHeader = curCells.filter(
      (c) => !(c.depth === 0 && (c.role === "domain" || c.role === "hypothesis")),
    );
    const goalIdx = nonHeader.findIndex((c) => isCellOpenHole(c));
    const updated =
      goalIdx >= 0
        ? [...nonHeader.slice(0, goalIdx), newCell, ...nonHeader.slice(goalIdx)]
        : [...nonHeader, newCell];
    void dispatchDagOp(["@sheet", updated]);
  }, [inlineDraft, activeNode, dispatchDagOp]);

  const theoriesMap = useMemo(() => {
    const m = new Map<string, SequentSummary[]>();
    for (const s of sequents) {
      const list = m.get(s.theory) ?? [];
      list.push(s);
      m.set(s.theory, list);
    }
    return m;
  }, [sequents]);

  // Sibling variations at the active node's parent in the Proof-DAG
  const parentNode = activeNode?.parent_id ? nodeById.get(activeNode.parent_id) ?? null : null;
  const siblingIds = parentNode ? parentNode.children_ids.filter((id) => nodeById.has(id)) : [];
  const childIds = activeNode ? activeNode.children_ids.filter((id) => nodeById.has(id)) : [];

  const refutedCells = useMemo(
    () => (activeNode?.sheet.cells ?? []).filter((c) => c.status === "refuted" && c.w_neg),
    [activeNode],
  );
  const undecidableCells = useMemo(
    () =>
      (activeNode?.sheet.cells ?? []).filter(
        (c) => c.status === "undecidable" && (c.w_pos || c.w_neg) && !isCellOpenHole(c),
      ),
    [activeNode],
  );
  const openGoals = activeNode?.verification?.proof_state?.goals ?? [];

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

            {/* Quiet Proof-DAG navigation breadcrumbs (only when history or variations exist) */}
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

            {/* Single Composed Interactive Fitch Derivation (`Dragology` SVG) */}
            <FitchStage
              key={activeSequent.id}
              cells={optimisticCells ?? activeNode.sheet.cells}
              rules={activeNode.sheet.rules ?? []}
              diagnostics={activeNode.verification?.diagnostics ?? []}
              darkMode={darkMode}
              searchingHole={searchingHole}
              onCommitCells={handleCommitCells}
              onEditCellInline={(cell) => {
                if (cell.depth === 0 && (cell.role === "domain" || cell.role === "hypothesis")) {
                  return;
                }
                const cite =
                  cell.rule && cell.rule !== "?"
                    ? ` [${cell.rule}${cell.refs.length ? " " + cell.refs.join(", ") : ""}]`
                    : "";
                const prefix = cell.label && cell.role !== "goal" ? `${cell.label} : ` : "";
                setInlineDraft({
                  mode: "edit",
                  cellId: cell.id,
                  depth: cell.depth,
                  text: `${prefix}${cell.formula}${cite}`,
                });
              }}
              onSearchHole={(cell) => void handleSearchHole(cell)}
            />

            {/* Borderless in-place line input when typing a step */}
            {inlineDraft ? (
              <div className="inline-editor-row">
                <span style={{ fontSize: "0.88rem", color: "var(--ink-faint)" }}>
                  {"│ ".repeat(inlineDraft.depth + 1)}
                </span>
                <input
                  className="inline-editor-input"
                  value={inlineDraft.text}
                  onChange={(e) =>
                    setInlineDraft((d) => (d ? { ...d, text: e.target.value } : null))
                  }
                  placeholder="e.g. h1 : 0 <= (a - b)*(a - b) [Have: exact MathWars.int_sq_nonneg (a - b)]  (Tab indents bar)"
                  autoFocus
                  onKeyDown={(e) => {
                    if (e.key === "Tab") {
                      e.preventDefault();
                      setInlineDraft((d) =>
                        d
                          ? {
                              ...d,
                              depth: Math.max(0, Math.min(5, d.depth + (e.shiftKey ? -1 : 1))),
                            }
                          : null,
                      );
                    } else if (e.key === "Enter") {
                      e.preventDefault();
                      submitInlineDraft();
                    } else if (e.key === "Escape") {
                      setInlineDraft(null);
                    }
                  }}
                />
                <button type="button" className="quiet-action" onClick={submitInlineDraft}>
                  enter
                </button>
                <button
                  type="button"
                  className="quiet-action"
                  onClick={() => setInlineDraft(null)}
                >
                  esc
                </button>
              </div>
            ) : (
              <div style={{ marginTop: "0.35rem" }}>
                <button
                  type="button"
                  className="quiet-action"
                  onClick={() => {
                    const openGoal = activeNode.sheet.cells.find((c) => isCellOpenHole(c));
                    setInlineDraft({
                      mode: "append",
                      depth: openGoal ? openGoal.depth : 0,
                      text: "",
                    });
                  }}
                >
                  + add line
                </button>
              </div>
            )}

            {errorNotice && (
              <p style={{ color: "var(--ink-refuted)", fontSize: "0.92rem" }}>{errorNotice}</p>
            )}

            {/* Post-Solve Solutions (unlocked automatically upon reaching 0 open obligations) */}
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
                          Clear ({sol.clear_score.toFixed(2)})
                        </button>
                        <button
                          type="button"
                          className="quiet-action"
                          onClick={async () => {
                            await voteSolution(sol.id, "clever");
                            await loadSolutionsIfUnlocked(activeSequent.id, solutionAxis);
                          }}
                        >
                          Clever ({sol.clever_score.toFixed(2)})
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

      {/* Right Tufte Margin Column: Linked Domain Figure + Constructive Judgments */}
      <aside className="margin-column">
        {activeSequent && activeNode && (
          <>
            <DomainFigure
              key={activeSequent.id}
              sheet={activeNode.sheet}
              fallbackExpression={activeSequent.repl_expression}
              witness={witness}
              onWitnessChange={setWitness}
              darkMode={darkMode}
            />

            {/* Verification status */}
            {activeNode.verification?.verified && (
              <div className="margin-section">
                <div className="margin-label">Derivation Verified</div>
                <div style={{ color: "var(--ink-proved)" }}>
                  ∎ {activeNode.verification.constructive ? "Constructive" : "Classical"} proof
                  verified in Lean 4 ({activeNode.verification.elapsed_ms} ms).
                </div>
              </div>
            )}

            {/* Constructive Countermodel Witnesses (`Refuted`) */}
            {refutedCells.map((c) => (
              <div key={c.id} className="margin-section">
                <div className="margin-label">Countermodel Witness</div>
                <div style={{ color: "var(--ink-refuted)" }}>
                  Refuted at{" "}
                  {Object.entries(c.w_neg ?? {})
                    .map(([k, v]) => `${k} = ${v}`)
                    .join(", ")}
                  .{" "}
                  <button
                    type="button"
                    className="quiet-action"
                    style={{ color: "var(--ink-refuted)", textDecoration: "underline" }}
                    onClick={() => void dispatchDagOp(["@negate", c.id])}
                  >
                    negate with witness
                  </button>
                </div>
              </div>
            ))}

            {/* Scope Independence (`Undecidable from Γ`) */}
            {undecidableCells.map((c) => (
              <div key={c.id} className="margin-section">
                <div className="margin-label">Undecidable from Γ</div>
                <div>
                  Line {c.label || c.id} holds at (
                  {Object.entries(c.w_pos ?? {})
                    .map(([k, v]) => `${k}=${v}`)
                    .join(", ")}
                  ) and fails at (
                  {Object.entries(c.w_neg ?? {})
                    .map(([k, v]) => `${k}=${v}`)
                    .join(", ")}
                  ); strengthen an enclosing hypothesis.
                </div>
              </div>
            ))}

            {/* Open Typed Holes (`lean-beam` ProofState) */}
            {openGoals.length > 0 && (
              <div className="margin-section">
                <div className="margin-label">Open Obligations ({openGoals.length})</div>
                {openGoals.map((g, idx) => (
                  <div
                    key={idx}
                    style={{
                      fontFamily: "var(--font-math)",
                      color: "var(--ink)",
                      marginBottom: "0.45rem",
                    }}
                  >
                    {g.userName ? <em style={{ color: "var(--ink-muted)" }}>{g.userName}: </em> : null}
                    ⊢ {g.target}
                  </div>
                ))}
              </div>
            )}

            {/* Subtle interaction guide */}
            {!activeNode.verification?.verified && (
              <div className="margin-section" style={{ fontSize: "0.88rem" }}>
                <div className="margin-label">Direct Manipulation</div>
                <div>
                  Click a goal connective (<em>→</em>, <em>¬</em>, <em>∧</em>) to open a
                  subordinate Fitch bar. Drag any visible hypothesis, term, or lemma onto a
                  matching formula to link or rewrite; click <em>?</em> on an open obligation to
                  branch-search.
                </div>
              </div>
            )}
          </>
        )}
      </aside>
    </div>
  );
}

import {
  type Draggable,
  DraggableRenderer,
  type DragSpec,
  type Svgx,
  translate,
} from "dragology";
import React, { useEffect, useMemo, useRef, useState } from "react";
import {
  collectOccurrences,
  computeDragMovesForSubformula,
  computeRootConnectiveAction,
  computeRowOutlineMoves,
  isCellOpenHole,
  stampCellIntrinsicIds,
  stripIntrinsicIds,
  type SubformulaOccurrence,
} from "./mathEngine";
import { replaceTrailingSymbolToken, upsertTrailingCitationTactic } from "./formulaParser";
import { layoutMathBox } from "./mathSvgLayout";
import type {
  BeamGoal,
  KernelDiagnostic,
  MathJson,
  SheetCell,
  WorkspaceSymbolHint,
} from "./types";

export interface LiveRowProbeFeedback {
  busy: boolean;
  lattice?: SheetCell["lattice"];
  diagnostic?: string;
  counterexample?: Record<string, string> | null;
  goals?: BeamGoal[];
  tryThis?: string[];
  symbols?: WorkspaceSymbolHint[];
}

export interface FitchDragState {
  cells: SheetCell[];
  highlightIds: string[];
  commitReady?: boolean;
}

export interface InlineRowEditTarget {
  cellId: string;
  mode: "edit" | "append";
  depth: number;
  initialText: string;
  placeholder?: string;
  promptLabel?: string;
}

interface FitchPalette {
  ink: string;
  muted: string;
  faint: string;
  verified: string;
  erroneous: string;
  hole: string;
  linkWash: string;
  linkInk: string;
  errorWash: string;
  paper: string;
}

const LIGHT_PALETTE: FitchPalette = {
  ink: "#111111",
  muted: "#5a5953",
  faint: "#8a8880",
  verified: "#1b5e43",
  erroneous: "#99261f",
  hole: "#7c5816",
  linkWash: "rgba(29, 78, 216, 0.12)",
  linkInk: "#1e40af",
  errorWash: "rgba(153, 38, 31, 0.08)",
  paper: "#fffff8",
};

const DARK_PALETTE: FitchPalette = {
  ink: "#dddddd",
  muted: "#9a9890",
  faint: "#6c6a63",
  verified: "#6ee7b7",
  erroneous: "#f88b84",
  hole: "#fcd34d",
  linkWash: "rgba(96, 165, 250, 0.18)",
  linkInk: "#93c5fd",
  errorWash: "rgba(248, 139, 132, 0.11)",
  paper: "#151515",
};

interface BarSpan {
  depth: number;
  startVisIdx: number;
  endVisIdx: number;
  lastHypVisIdx: number | null;
}

/** Compute unbroken vertical Fitch scope bar spans across visible proof rows. */
function computeFitchBarSpans(visCells: SheetCell[]): BarSpan[] {
  const spans: BarSpan[] = [];
  if (visCells.length === 0) return spans;

  let mainLastHyp: number | null = null;
  for (let i = 0; i < visCells.length; i++) {
    if (
      visCells[i].depth === 0 &&
      visCells[i].role === "hypothesis" &&
      mainLastHyp === (i === 0 ? null : i - 1)
    ) {
      mainLastHyp = i;
    } else if (visCells[i].depth === 0 && visCells[i].role !== "hypothesis") {
      break;
    }
  }
  spans.push({
    depth: 0,
    startVisIdx: 0,
    endVisIdx: visCells.length - 1,
    lastHypVisIdx: mainLastHyp,
  });

  const maxD = Math.max(0, ...visCells.map((c) => c.depth));
  for (let d = 1; d <= maxD; d++) {
    let i = 0;
    while (i < visCells.length) {
      if (visCells[i].depth >= d) {
        const start = i;
        let lastHyp: number | null = null;
        let seenBodyAtD = false;
        while (i < visCells.length && visCells[i].depth >= d) {
          if (visCells[i].depth === d && visCells[i].role === "hypothesis" && seenBodyAtD) {
            break;
          }
          if (visCells[i].depth === d) {
            if (visCells[i].role === "hypothesis" && !seenBodyAtD) {
              lastHyp = i;
            } else {
              seenBodyAtD = true;
            }
          } else {
            seenBodyAtD = true;
          }
          i++;
        }
        spans.push({
          depth: d,
          startVisIdx: start,
          endVisIdx: i - 1,
          lastHypVisIdx: lastHyp,
        });
      } else {
        i++;
      }
    }
  }
  return spans;
}

/**
 * Dragology ComponentHost (`<foreignObject>`) portal component for in-place Fitch row editing.
 * Per Dragology docs/AGENTS.md: HTML inside `<foreignObject>` must be encapsulated in a React
 * component, and interactive controls stop `onPointerDown` propagation.
 */
function HostedRowEditor({
  initialText,
  depth,
  placeholder,
  promptLabel,
  onProbe,
  onSubmit,
  onIndentDelta,
  onCancel,
}: {
  initialText: string;
  depth: number;
  placeholder?: string;
  promptLabel?: string;
  onProbe?: (
    text: string,
    curDepth: number,
    signal: AbortSignal,
  ) => Promise<Omit<LiveRowProbeFeedback, "busy"> | null>;
  onSubmit: (text: string, finalDepth: number) => void;
  onIndentDelta: (nextDepth: number) => void;
  onCancel: () => void;
}) {
  const [text, setText] = useState(initialText);
  const [curDepth, setCurDepth] = useState(depth);
  const [feedback, setFeedback] = useState<LiveRowProbeFeedback>({ busy: false });
  const onProbeRef = useRef(onProbe);
  onProbeRef.current = onProbe;

  useEffect(() => {
    setCurDepth(depth);
  }, [depth]);

  useEffect(() => {
    const fn = onProbeRef.current;
    if (!fn) return;
    const trimmed = text.trim();
    if (!trimmed) {
      setFeedback({ busy: false });
      return;
    }
    const ctrl = new AbortController();
    setFeedback((prev) => ({ ...prev, busy: true }));
    const timer = window.setTimeout(() => {
      fn(trimmed, curDepth, ctrl.signal)
        .then((res) => {
          if (!ctrl.signal.aborted) {
            setFeedback(res ? { busy: false, ...res } : { busy: false });
          }
        })
        .catch(() => {
          if (!ctrl.signal.aborted) {
            setFeedback({ busy: false });
          }
        });
    }, 240);
    return () => {
      window.clearTimeout(timer);
      ctrl.abort();
    };
  }, [text, curDepth]);

  const applyTryThis = (suggestion: string) => {
    setText(upsertTrailingCitationTactic(text, suggestion.trim()));
  };

  const applySymbol = (symName: string) => {
    setText(replaceTrailingSymbolToken(text, symName));
  };

  const ceEntries = Object.entries(feedback.counterexample ?? {});
  const firstGoal = feedback.goals?.[0];

  return (
    <div
      className="hosted-fitch-editor-stack"
      onPointerDown={(e) => e.stopPropagation()}
      onClick={(e) => e.stopPropagation()}
    >
      <div className="hosted-fitch-editor">
        {promptLabel && (
          <span
            style={{
              fontFamily: "var(--font-math)",
              fontSize: "0.92rem",
              color: "var(--ink-muted)",
              whiteSpace: "nowrap",
              marginRight: "0.35rem",
            }}
          >
            {promptLabel}
          </span>
        )}
        <input
          className="hosted-fitch-input"
          value={text}
          autoFocus
          placeholder={
            placeholder ||
            "h1 : 0 <= (a - b)^2  or  0 <= (a - b)^2 [exact MathWars.int_sq_nonneg (a - b)]"
          }
          onChange={(e) => setText(e.target.value)}
          onKeyDown={(e) => {
            if (e.key === "Tab") {
              e.preventDefault();
              const nextD = Math.max(0, Math.min(5, curDepth + (e.shiftKey ? -1 : 1)));
              setCurDepth(nextD);
              onIndentDelta(nextD);
            } else if (e.key === "Enter") {
              e.preventDefault();
              onSubmit(text, curDepth);
            } else if (e.key === "Escape") {
              e.preventDefault();
              onCancel();
            }
          }}
        />
        <button
          type="button"
          className="quiet-action"
          title="Outdent Fitch bar (Shift+Tab)"
          disabled={curDepth <= 0}
          onClick={() => {
            const nextD = Math.max(0, curDepth - 1);
            setCurDepth(nextD);
            onIndentDelta(nextD);
          }}
        >
          ⇤
        </button>
        <button
          type="button"
          className="quiet-action"
          title="Indent into subordinate Fitch bar (Tab)"
          disabled={curDepth >= 5}
          onClick={() => {
            const nextD = Math.min(5, curDepth + 1);
            setCurDepth(nextD);
            onIndentDelta(nextD);
          }}
        >
          ⇥
        </button>
        <button
          type="button"
          className="quiet-action"
          onClick={() => onSubmit(text, curDepth)}
        >
          ↵
        </button>
        <button type="button" className="quiet-action" onClick={onCancel}>
          esc
        </button>
      </div>
      <div className="hosted-fitch-probe-bar">
        {feedback.busy && <span className="probe-muted">checking…</span>}
        {!feedback.busy && ceEntries.length > 0 && (
          <span className="probe-err">
            refuted at {ceEntries.map(([k, v]) => `${k}=${v}`).join(", ")}
          </span>
        )}
        {!feedback.busy && ceEntries.length === 0 && feedback.diagnostic && (
          <span className="probe-err">
            {feedback.diagnostic.split("\n")[0]}
          </span>
        )}
        {!feedback.busy &&
          ceEntries.length === 0 &&
          !feedback.diagnostic &&
          feedback.lattice === "proved" && (
            <span className="probe-ok">✓ verified</span>
          )}
        {!feedback.busy &&
          ceEntries.length === 0 &&
          !feedback.diagnostic &&
          feedback.lattice === "contradiction" && (
            <span className="probe-ok">⊥ contradiction reached</span>
          )}
        {firstGoal && !feedback.diagnostic && (
          <span className="probe-muted">⊢ {firstGoal.target}</span>
        )}
        {feedback.tryThis?.slice(0, 1).map((tt, idx) => (
          <button
            key={idx}
            type="button"
            className="quiet-action probe-pill"
            onClick={() => applyTryThis(tt)}
          >
            Try: {tt}
          </button>
        ))}
        {feedback.symbols?.slice(0, 2).map((sym) => (
          <button
            key={sym.name}
            type="button"
            className="quiet-action probe-pill"
            title={sym.signature}
            onClick={() => applySymbol(sym.name)}
          >
            {sym.name}
          </button>
        ))}
      </div>
    </div>
  );
}

export interface FitchStageProps {
  cells: SheetCell[];
  diagnostics: KernelDiagnostic[];
  darkMode: boolean;
  readOnly?: boolean;
  searchingHole: boolean;
  probedWitness: { x: number; y: number };
  editingTarget: InlineRowEditTarget | null;
  onStartEditRow: (target: InlineRowEditTarget | null) => void;
  onProbeEditRow?: (
    target: InlineRowEditTarget,
    rawText: string,
    curDepth: number,
    signal: AbortSignal,
  ) => Promise<Omit<LiveRowProbeFeedback, "busy"> | null>;
  onCommitEditRow: (target: InlineRowEditTarget, rawText: string, finalDepth: number) => void;
  onTogglePlot: (cellIds: string[], nextVal: boolean) => void;
  onCommitCells: (nextCells: SheetCell[]) => void;
  onSearchHole: (cell: SheetCell) => void;
}

const FONT_SIZE = 19;
const NUM_COL_W = 24;
const TOGGLE_X = 36;
const BARS_START_X = 52;
const BAR_INDENT = 20;
const FORMULA_PAD_L = 12;

export function FitchStage({
  cells,
  diagnostics,
  darkMode,
  readOnly = false,
  searchingHole,
  probedWitness,
  editingTarget,
  onStartEditRow,
  onProbeEditRow,
  onCommitEditRow,
  onTogglePlot,
  onCommitCells,
  onSearchHole,
}: FitchStageProps) {
  const pal = darkMode ? DARK_PALETTE : LIGHT_PALETTE;
  const wrapRef = useRef<HTMLDivElement | null>(null);
  const [stageWidth, setStageWidth] = useState<number>(640);

  useEffect(() => {
    const el = wrapRef.current;
    if (!el || typeof ResizeObserver === "undefined") return;
    const ro = new ResizeObserver((entries) => {
      for (const entry of entries) {
        const w = Math.floor(entry.contentRect.width);
        if (w >= 360) setStageWidth(w);
      }
    });
    ro.observe(el);
    return () => ro.disconnect();
  }, []);

  const justColX = Math.max(360, stageWidth - 135);

  const diagByCell = useMemo(() => {
    const m = new Map<string, string>();
    for (const d of diagnostics) {
      if (d.fitch_line_id && d.severity === "error") {
        m.set(d.fitch_line_id, d.message);
      }
    }
    return m;
  }, [diagnostics]);

  const stampedCells = useMemo(
    () => cells.map((c) => stampCellIntrinsicIds(c)),
    [cells],
  );

  const controlledState = useMemo<FitchDragState>(
    () => ({ cells: stampedCells, highlightIds: [] }),
    [stampedCells],
  );

  const stageHeight = useMemo(() => {
    const domainVars = cells.filter((c) => c.role === "domain");
    const visCount = cells.filter((c) => c.role !== "domain").length;
    const domH = domainVars.length > 0 ? 28 : 0;
    const extraEdit = editingTarget ? 26 : 0;
    const extraAppend = editingTarget?.mode === "append" ? 66 : 0;
    return Math.max(150, domH + visCount * 46 + extraEdit + extraAppend + 32);
  }, [cells, editingTarget]);

  const draggable: Draggable<FitchDragState> = useMemo(
    () =>
      ({ state, d, draggedId, setState, isTracking }) => {
        const curCells = state.cells;
        const highlighted = new Set(state.highlightIds);

        const occByNodeId = new Map<string, SubformulaOccurrence>();
        if (!isTracking) {
          curCells.forEach((c, idx) => {
            if (c.role === "domain") return;
            const occs = collectOccurrences(c, idx, isCellOpenHole(c) ? "pos" : "neg");
            for (const o of occs) occByNodeId.set(o.nodeId, o);
          });
        }

        const buildNodeDragSpec = (nodeId: string, _path: number[], _rawNode: MathJson) => {
          if (readOnly || isTracking || editingTarget) return undefined;
          const occ = occByNodeId.get(nodeId);
          if (!occ) return undefined;
          const moves = computeDragMovesForSubformula(curCells, occ);
          if (moves.length === 0) return undefined;

          return () => {
            const targetIds = moves
              .map((m) => m.targetNodeId)
              .filter((x): x is string => Boolean(x));
            const hiState: FitchDragState = {
              cells: curCells,
              highlightIds: targetIds,
            };
            const specs: DragSpec<FitchDragState>[] = moves.map((m) => {
              const commitState: FitchDragState = {
                cells: m.nextCells,
                highlightIds: [],
                commitReady: true,
              };
              if (m.mode === "repositional") {
                // graspable-math.tsx line 611: repositional floating preview over intrinsic subterm IDs!
                const previewState: FitchDragState = {
                  cells: m.previewCells ?? m.nextCells,
                  highlightIds: [],
                };
                return d.fixed(previewState).onDrop(commitState).withFloating();
              }
              return d
                .dropTarget(m.targetNodeId!, commitState, { boundsState: hiState })
                .withFloating();
            });
            const far = d.fixed(hiState).onDrop(state).withFloating();
            return d.closest(specs).withBranchTransition(150).whenFar(far);
          };
        };

        const buildRowOutlineDragSpec = (fullIdx: number) => {
          if (readOnly || isTracking || editingTarget) return undefined;
          const { states: rowCandidates, withoutState } = computeRowOutlineMoves(curCells, fullIdx);
          if (rowCandidates.length <= 1) return undefined;
          return () => {
            const states: FitchDragState[] = rowCandidates.map((nextCells) => ({
              cells: nextCells,
              highlightIds: [],
              commitReady: true,
            }));
            const farState: FitchDragState = {
              cells: withoutState,
              highlightIds: [],
              commitReady: withoutState !== curCells,
            };
            return d.closest(states).whenFar(farState).withFloating();
          };
        };

        const domainCells = curCells.filter((c) => c.role === "domain" && c.domain);
        const visEntries: { cell: SheetCell; fullIdx: number }[] = [];
        curCells.forEach((c, fullIdx) => {
          if (c.role !== "domain") visEntries.push({ cell: c, fullIdx });
        });

        let cursorY = 10;
        const proofTopY = cursorY;
        const headerElements: Svgx[] = [];
        if (domainCells.length > 0) {
          const bySort = new Map<string, string[]>();
          for (const dc of domainCells) {
            const s =
              dc.domain?.sort === "Booleans"
                ? "Prop"
                : dc.domain?.sort === "NaturalNumbers"
                  ? "ℕ"
                  : dc.domain?.sort === "Rationals"
                    ? "ℚ"
                    : dc.domain?.sort === "RealNumbers"
                      ? "ℝ"
                      : "ℤ";
            const arr = bySort.get(s) ?? [];
            arr.push(dc.domain!.var);
            bySort.set(s, arr);
          }
          const flagText = Array.from(bySort.entries())
            .map(([sortSym, vars]) =>
              sortSym === "Prop"
                ? `[${vars.join(", ")} : Prop]`
                : `[${vars.join(", ")} ∈ ${sortSym}]`,
            )
            .join("  ");
          headerElements.push(
            <text
              dragologyKey="flagged-vars"
              x={BARS_START_X + 10}
              y={cursorY + 15}
              fontSize={15}
              fontFamily='"STIX Two Math", "STIX Two Text", serif'
              fill={pal.muted}
              pointerEvents="none"
            >
              {flagText}
            </text>,
          );
          cursorY += 26;
        }

        const rowMetrics: {
          topY: number;
          baselineY: number;
          bottomY: number;
          formulaX: number;
          formulaRightX: number;
        }[] = [];
        const rowElements: Svgx[] = [];

        const gutterElements: Svgx[] = [];

        visEntries.forEach(({ cell, fullIdx }, visIdx) => {
          const introAction = readOnly
            ? null
            : computeRootConnectiveAction(curCells, fullIdx, probedWitness);
          const isOpen = isCellOpenHole(cell);
          const isEditingThis =
            !readOnly && editingTarget?.mode === "edit" && editingTarget.cellId === cell.id;
          const activeDepth = isEditingThis ? editingTarget.depth : cell.depth;
          const indentOffset = activeDepth * BAR_INDENT;
          const localFormulaX = BARS_START_X + FORMULA_PAD_L;
          const formulaX = indentOffset + localFormulaX;
          const localJustX = justColX - indentOffset;
          const isLockedHeader =
            readOnly || (cell.depth === 0 && (cell.role === "domain" || cell.role === "hypothesis"));
          const diagErr = diagByCell.get(cell.id) || cell.diagnostic || cell.scope_error;
          const isErrorHole = Boolean(diagErr) || cell.hole_kind === "error_hole";
          const isRefuted = cell.lattice === "refuted" && !isOpen;
          const isProvedOrBot =
            cell.lattice === "proved" || cell.lattice === "contradiction";

          const box = layoutMathBox(
            cell.math_json,
            [],
            {
              cellId: cell.id,
              fontSize: FONT_SIZE,
              inkColor: isErrorHole || isRefuted ? pal.erroneous : pal.ink,
              mutedColor: pal.muted,
              linkWashColor: pal.linkWash,
              linkInkColor: pal.linkInk,
              highlightedIds: highlighted,
              draggedId,
              getDragSpec: buildNodeDragSpec,
              rootConnectiveAction: introAction
                ? () => {
                    const nextState: FitchDragState = {
                      cells: introAction.nextCells,
                      highlightIds: [],
                      commitReady: true,
                    };
                    setState(nextState, { transition: 240 });
                    onCommitCells(introAction.nextCells);
                  }
                : null,
            },
            0,
          );

          const rowTop = cursorY;
          const asc = Math.max(17, box.asc);
          const desc = Math.max(9, box.desc);
          const baselineOffset = asc + 6;
          const rowHeight = isEditingThis ? 64 : baselineOffset + desc + 10;
          const rowBottom = rowTop + rowHeight;

          const openEdit = () => {
            if (isLockedHeader) return;
            if (isOpen && cell.role === "goal") {
              onStartEditRow({
                cellId: cell.id,
                mode: "edit",
                depth: cell.depth,
                initialText: "",
                promptLabel: `⊢ ${cell.formula}`,
                placeholder:
                  "justify goal (e.g. omega, decide, exact MathWars.int_am_gm a b, →E hqr, hq, exact?)",
              });
              return;
            }
            if (isOpen) {
              const prefix = cell.label ? `${cell.label} : ` : "";
              onStartEditRow({
                cellId: cell.id,
                mode: "edit",
                depth: cell.depth,
                initialText: "",
                promptLabel: `${prefix}${cell.formula}`,
                placeholder:
                  "justify step (e.g. omega, →E hpq, hp, exact ...) or type label : new_formula",
              });
              return;
            }
            const tacSuffix = cell.tactic
              ? ` [${cell.tactic}]`
              : cell.rule
                ? ` [${cell.rule}${cell.refs.length ? " " + cell.refs.join(", ") : ""}]`
                : "";
            const sep = cell.role === "let" ? ":=" : ":";
            const prefix = cell.label && cell.role !== "goal" ? `${cell.label} ${sep} ` : "";
            onStartEditRow({
              cellId: cell.id,
              mode: "edit",
              depth: cell.depth,
              initialText: `${prefix}${cell.formula}${tacSuffix}`,
              placeholder: "edit formula or [justification]",
            });
          };

          let localCurX = localFormulaX;
          const prefixEls: Svgx[] = [];
          if (!isEditingThis) {
            if (cell.role === "goal") {
              prefixEls.push(
                <text
                  dragologyKey="turnstile"
                  x={localCurX}
                  y={baselineOffset}
                  fontSize={17}
                  fontFamily='"STIX Two Math", serif'
                  fill={isOpen ? pal.hole : pal.verified}
                  onPointerDown={readOnly ? undefined : (e) => e.stopPropagation()}
                  onClick={readOnly ? undefined : openEdit}
                  style={readOnly ? undefined : { cursor: "pointer" }}
                >
                  ⊢
                </text>,
              );
              localCurX += 18;
            } else if (cell.label) {
              const sep = cell.role === "let" ? ":=" : ":";
              const lblStr = `${cell.label} ${sep}`;
              prefixEls.push(
                <text
                  dragologyKey="lbl"
                  x={localCurX}
                  y={baselineOffset}
                  fontSize={15.5}
                  fontStyle="italic"
                  fontFamily='"STIX Two Text", serif'
                  fill={pal.faint}
                  onPointerDown={isLockedHeader ? undefined : (e) => e.stopPropagation()}
                  onClick={isLockedHeader ? undefined : openEdit}
                  style={isLockedHeader ? undefined : { cursor: "pointer" }}
                >
                  {lblStr}
                </text>,
              );
              localCurX += lblStr.length * 8.2 + 10;
            }
          }

          let justText = cell.rule === "Hypothesis" ? "Hyp" : cell.rule;
          if (cell.refs.length > 0 && !isOpen) {
            justText = `${justText} ${cell.refs.join(", ")}`;
          } else if (!isOpen && cell.tactic && (!justText || justText === "Have")) {
            justText = cell.tactic.length > 20 ? `${cell.tactic.slice(0, 19)}…` : cell.tactic;
          }
          if (isOpen) {
            justText = "◯ justify";
          }

          const handleCircleToggle = (e: React.MouseEvent) => {
            e.stopPropagation();
            if (readOnly) return;
            if (cell.depth >= 1 && cell.role === "hypothesis") {
              const scopeIds: string[] = [cell.id];
              for (let k = visIdx + 1; k < visEntries.length; k++) {
                if (visEntries[k].cell.depth >= cell.depth) {
                  scopeIds.push(visEntries[k].cell.id);
                } else {
                  break;
                }
              }
              onTogglePlot(scopeIds, !cell.plotted);
            } else {
              onTogglePlot([cell.id], !cell.plotted);
            }
          };

          const rowColor = cell.plot_color || pal.muted;
          const rowOutlineDrag = buildRowOutlineDragSpec(fullIdx);

          // Stationary left gutter (row numeral + Desmos visibility circle)
          gutterElements.push(
            <g id={`gutter-${cell.id}`} transform={translate(0, rowTop)}>
              <text
                dragologyKey="numeral"
                x={NUM_COL_W - 2}
                y={baselineOffset}
                textAnchor="end"
                fontSize={13.5}
                fontFamily='"STIX Two Text", serif'
                fill={pal.faint}
                pointerEvents="none"
              >
                {visIdx + 1}
              </text>
              {!readOnly && (
                <g
                  dragologyKey="plot-toggle"
                  transform={translate(TOGGLE_X, baselineOffset - 5)}
                  onPointerDown={(e) => e.stopPropagation()}
                  onClick={handleCircleToggle}
                  style={{ cursor: "pointer" }}
                >
                  <circle r={9} fill="transparent" />
                  <circle
                    r={4.8}
                    fill={cell.plotted ? rowColor : "transparent"}
                    stroke={rowColor}
                    strokeWidth={1.35}
                    opacity={cell.plotted ? 0.92 : 0.45}
                  />
                </g>
              )}
            </g>,
          );

          // Draggable `outline.tsx` row group positioned at `(activeDepth * BAR_INDENT, rowTop)` so 2D drags track depth & vertical order!
          rowElements.push(
            <g
              id={`row-${cell.id}`}
              transform={translate(indentOffset, rowTop)}
              dragologyZIndex={draggedId === `row-${cell.id}` ? "/3" : undefined}
              dragologyEmergeFrom={cell.emergeFromId}
              dragologyOnDrag={rowOutlineDrag}
              onDoubleClick={readOnly ? undefined : openEdit}
            >
              <rect
                dragologyKey="err-membrane"
                x={localFormulaX - 6}
                y={2}
                width={Math.max(120, localJustX - localFormulaX + 60)}
                height={rowHeight - 6}
                rx={4}
                fill={pal.errorWash}
                stroke={pal.erroneous}
                strokeWidth={1}
                strokeDasharray="3 3"
                opacity={isErrorHole && !isEditingThis ? 1 : 0}
                pointerEvents="none"
              />

              {rowOutlineDrag && !isEditingThis && (
                <g dragologyKey="outline-grip" style={{ cursor: "grab" }}>
                  <rect
                    x={BARS_START_X + 1}
                    y={3}
                    width={FORMULA_PAD_L + 4}
                    height={Math.max(18, rowHeight - 6)}
                    fill="transparent"
                  />
                  <text
                    x={BARS_START_X + 3.5}
                    y={baselineOffset - 1}
                    fontSize={12}
                    fill={pal.faint}
                    opacity={0.6}
                    pointerEvents="none"
                  >
                    ⋮
                  </text>
                </g>
              )}

              {isEditingThis && editingTarget ? (
                <foreignObject
                  x={localFormulaX - 4}
                  y={2}
                  width={Math.max(240, stageWidth - formulaX - 8)}
                  height={60}
                >
                  <HostedRowEditor
                    initialText={editingTarget.initialText}
                    depth={editingTarget.depth}
                    placeholder={editingTarget.placeholder}
                    promptLabel={editingTarget.promptLabel}
                    onProbe={
                      onProbeEditRow
                        ? (txt, dCur, sig) => onProbeEditRow(editingTarget, txt, dCur, sig)
                        : undefined
                    }
                    onIndentDelta={(nextDepth) =>
                      onStartEditRow({ ...editingTarget, depth: nextDepth })
                    }
                    onSubmit={(txt, finalDepth) =>
                      onCommitEditRow(editingTarget, txt, finalDepth)
                    }
                    onCancel={() => onStartEditRow(null)}
                  />
                </foreignObject>
              ) : (
                <g dragologyKey="row-body">
                  {prefixEls}
                  {box.draw(localCurX, baselineOffset)}

                  <g
                    dragologyKey="just-col"
                    transform={translate(localJustX, baselineOffset)}
                    onPointerDown={readOnly ? undefined : (e) => e.stopPropagation()}
                    onClick={isLockedHeader ? undefined : openEdit}
                    style={{ cursor: isLockedHeader ? "default" : "pointer" }}
                  >
                    <text
                      x={0}
                      y={0}
                      fontSize={14.5}
                      fontFamily='"STIX Two Text", serif'
                      fill={
                        isErrorHole || isRefuted
                          ? pal.erroneous
                          : isOpen
                            ? pal.hole
                            : isProvedOrBot
                              ? pal.verified
                              : pal.muted
                      }
                    >
                      {cell.lattice === "contradiction" && !isOpen ? `${justText} · ⊥` : justText}
                    </text>
                  </g>
                </g>
              )}
            </g>,
          );

          rowMetrics.push({
            topY: rowTop,
            baselineY: rowTop + baselineOffset,
            bottomY: rowBottom,
            formulaX,
            formulaRightX: indentOffset + localCurX + box.w,
          });
          cursorY = rowBottom;
        });

        if (editingTarget?.mode === "append") {
          const appendX = BARS_START_X + editingTarget.depth * BAR_INDENT + FORMULA_PAD_L;
          rowElements.push(
            <g id="row-append-draft" transform={translate(0, cursorY)}>
              <foreignObject
                x={appendX - 4}
                y={2}
                width={Math.max(240, stageWidth - appendX - 8)}
                height={60}
              >
                <HostedRowEditor
                  initialText={editingTarget.initialText}
                  depth={editingTarget.depth}
                  placeholder={editingTarget.placeholder}
                  promptLabel={editingTarget.promptLabel}
                  onProbe={
                    onProbeEditRow
                      ? (txt, dCur, sig) => onProbeEditRow(editingTarget, txt, dCur, sig)
                      : undefined
                  }
                  onIndentDelta={(nextDepth) =>
                    onStartEditRow({ ...editingTarget, depth: nextDepth })
                  }
                  onSubmit={(txt, finalDepth) =>
                    onCommitEditRow(editingTarget, txt, finalDepth)
                  }
                  onCancel={() => onStartEditRow(null)}
                />
              </foreignObject>
            </g>,
          );
          cursorY += 64;
        }

        const barElements: Svgx[] = [];
        const spans = computeFitchBarSpans(
          visEntries.map((e) =>
            editingTarget?.mode === "edit" && editingTarget.cellId === e.cell.id
              ? { ...e.cell, depth: editingTarget.depth }
              : e.cell,
          ),
        );
        spans.forEach((sp, sIdx) => {
          const barX = BARS_START_X + sp.depth * BAR_INDENT;
          const y1 =
            sp.depth === 0 && domainCells.length > 0
              ? proofTopY + 3
              : (rowMetrics[sp.startVisIdx]?.topY ?? proofTopY) + 3;
          const y2 = (rowMetrics[sp.endVisIdx]?.bottomY ?? cursorY) - 5;

          barElements.push(
            <line
              dragologyKey={`vbar-${sIdx}`}
              x1={barX}
              y1={y1}
              x2={barX}
              y2={y2}
              stroke={pal.ink}
              strokeWidth={1.2}
              pointerEvents="none"
            />,
          );

          if (sp.lastHypVisIdx !== null && rowMetrics[sp.lastHypVisIdx]) {
            const shelfY = rowMetrics[sp.lastHypVisIdx].bottomY - 2;
            const shelfW = Math.min(
              220,
              Math.max(76, rowMetrics[sp.lastHypVisIdx].formulaRightX - barX + 14),
            );
            barElements.push(
              <line
                dragologyKey={`hbar-${sIdx}`}
                x1={barX}
                y1={shelfY}
                x2={barX + shelfW}
                y2={shelfY}
                stroke={pal.ink}
                strokeWidth={1.2}
                pointerEvents="none"
              />,
            );
          }
        });

        return (
          <g>
            {headerElements}
            {barElements}
            {gutterElements}
            {rowElements}
          </g>
        );
      },
    [
      cells,
      pal,
      readOnly,
      justColX,
      stageWidth,
      diagByCell,
      searchingHole,
      probedWitness,
      editingTarget,
      onStartEditRow,
      onProbeEditRow,
      onCommitEditRow,
      onTogglePlot,
      onCommitCells,
      onSearchHole,
    ],
  );

  return (
    <div ref={wrapRef} className="fitch-stage-wrap">
      <DraggableRenderer
        draggable={draggable}
        state={controlledState}
        onDropState={(next) => {
          if (next.commitReady) {
            onCommitCells(
              next.cells.map((c) => ({
                ...c,
                math_json: stripIntrinsicIds(c.math_json),
              })),
            );
          }
        }}
        width={stageWidth}
        height={stageHeight}
      />
    </div>
  );
}

import {
  type Draggable,
  DraggableRenderer,
  type DragSpec,
  type Svgx,
  translate,
} from "dragology";
import React, { useMemo } from "react";
import {
  collectOccurrences,
  computeDragMovesForRule,
  computeDragMovesForSubformula,
  computeRootConnectiveAction,
  isCellOpenHole,
  type SubformulaOccurrence,
} from "./mathEngine";
import { layoutMathBox } from "./mathSvgLayout";
import type { KernelDiagnostic, MathJson, SheetCell, TheoryRule } from "./types";

export interface FitchDragState {
  cells: SheetCell[];
  highlightIds: string[];
  commitReady?: boolean;
}

interface FitchPalette {
  ink: string;
  muted: string;
  faint: string;
  proved: string;
  refuted: string;
  hole: string;
  linkWash: string;
  linkInk: string;
}

const LIGHT_PALETTE: FitchPalette = {
  ink: "#111111",
  muted: "#5a5953",
  faint: "#8a8880",
  proved: "#1b5e43",
  refuted: "#99261f",
  hole: "#7c5816",
  linkWash: "rgba(29, 78, 216, 0.12)",
  linkInk: "#1e40af",
};

const DARK_PALETTE: FitchPalette = {
  ink: "#dddddd",
  muted: "#9a9890",
  faint: "#6c6a63",
  proved: "#6ee7b7",
  refuted: "#f88b84",
  hole: "#fcd34d",
  linkWash: "rgba(96, 165, 250, 0.18)",
  linkInk: "#93c5fd",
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

  // Outer categorical/hypothetical main proof spine (depth 0)
  let mainLastHyp: number | null = null;
  for (let i = 0; i < visCells.length; i++) {
    if (visCells[i].depth === 0 && visCells[i].role === "hypothesis" && mainLastHyp === (i === 0 ? null : i - 1)) {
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

  // Nested subordinate proof bars (depth >= 1)
  const maxD = Math.max(0, ...visCells.map((c) => c.depth));
  for (let d = 1; d <= maxD; d++) {
    let i = 0;
    while (i < visCells.length) {
      if (visCells[i].depth >= d) {
        const start = i;
        let lastHyp: number | null = null;
        let seenBodyAtD = false;
        while (i < visCells.length && visCells[i].depth >= d) {
          if (visCells[i].depth === d) {
            if (visCells[i].role === "hypothesis" && !seenBodyAtD) {
              lastHyp = i;
            } else {
              seenBodyAtD = true;
            }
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

export interface FitchStageProps {
  cells: SheetCell[];
  rules: TheoryRule[];
  diagnostics: KernelDiagnostic[];
  darkMode: boolean;
  searchingHole: boolean;
  onCommitCells: (nextCells: SheetCell[]) => void;
  onEditCellInline: (cell: SheetCell) => void;
  onSearchHole: (cell: SheetCell) => void;
}

const FONT_SIZE = 19;
const NUM_COL_W = 28;
const BAR_INDENT = 20; // ~1.6em per subordinate Fitch scope (`fitch.sty`)
const FORMULA_PAD_L = 12;
const STAGE_WIDTH = 640;
const JUST_COL_X = 485;

export function FitchStage({
  cells,
  rules,
  diagnostics,
  darkMode,
  searchingHole,
  onCommitCells,
  onEditCellInline,
  onSearchHole,
}: FitchStageProps) {
  const pal = darkMode ? DARK_PALETTE : LIGHT_PALETTE;

  const diagByCell = useMemo(() => {
    const m = new Map<string, string>();
    for (const d of diagnostics) {
      if (d.fitch_line_id && d.severity === "error") {
        m.set(d.fitch_line_id, d.message);
      }
    }
    return m;
  }, [diagnostics]);

  const controlledState = useMemo<FitchDragState>(
    () => ({ cells, highlightIds: [] }),
    [cells],
  );

  // Measure total stage height dynamically from cell contents & rule header
  const stageHeight = useMemo(() => {
    const domainVars = cells.filter((c) => c.role === "domain");
    const visCount = cells.filter((c) => c.role !== "domain").length;
    const rulesH = rules.length > 0 ? 34 + Math.ceil(rules.length / 2) * 28 : 0;
    const domH = domainVars.length > 0 ? 28 : 0;
    return Math.max(180, rulesH + domH + visCount * 46 + 36);
  }, [cells, rules]);

  const draggable: Draggable<FitchDragState> = useMemo(
    () =>
      ({ state, d, draggedId, setState, isTracking }) => {
        const curCells = state.cells;
        const highlighted = new Set(state.highlightIds);

        // Index all subformula occurrences in current state (skip drag-spec construction during tracking renders!)
        const occByNodeId = new Map<string, SubformulaOccurrence>();
        if (!isTracking) {
          curCells.forEach((c, idx) => {
            if (c.role === "domain") return;
            const occs = collectOccurrences(c, idx, isCellOpenHole(c) ? "pos" : "neg");
            for (const o of occs) occByNodeId.set(o.nodeId, o);
          });
        }

        // Build Dragology spec for any subformula node
        const buildNodeDragSpec = (nodeId: string, _path: number[], _node: MathJson) => {
          if (isTracking) return undefined;
          const occ = occByNodeId.get(nodeId);
          if (!occ) return undefined;
          const moves = computeDragMovesForSubformula(curCells, occ);
          if (moves.length === 0) return undefined;

          return () => {
            const targetIds = moves.map((m) => m.targetNodeId);
            const hiState: FitchDragState = {
              cells: curCells,
              highlightIds: targetIds,
            };
            const specs: DragSpec<FitchDragState>[] = moves.map((m) => {
              const targetState: FitchDragState = {
                cells: m.nextCells,
                highlightIds: [],
                commitReady: true,
              };
              const base = d
                .dropTarget(m.targetNodeId, targetState, { boundsState: hiState })
                .withFloating();
              return m.continueNodeId
                ? base.withChaining({ draggedId: m.continueNodeId, transition: 180 })
                : base;
            });
            const far = d.fixed(hiState).onDrop(state).withFloating();
            return d.closest(specs).withBranchTransition(160).whenFar(far);
          };
        };

        // 1. Top Draggable Lemmas & Closed-Subproof Rules ("eat itself")
        let cursorY = 14;
        const ruleElements: Svgx[] = [];
        if (rules.length > 0) {
          ruleElements.push(
            <text
              dragologyKey="lemmas-hdr"
              x={NUM_COL_W + 8}
              y={cursorY + 10}
              fontSize={12}
              fontFamily='"STIX Two Text", serif'
              fontStyle="italic"
              fill={pal.faint}
              pointerEvents="none"
            >
              Lemmas (drag onto a term to apply)
            </text>,
          );
          cursorY += 24;

          rules.forEach((rule, rIdx) => {
            const col = rIdx % 2;
            const rx = NUM_COL_W + 8 + col * 285;
            const ry = cursorY + Math.floor(rIdx / 2) * 27;
            const ruleElemId = `lemma-${rule.id}`;
            const ruleMoves = isTracking ? [] : computeDragMovesForRule(curCells, rule);

            const ruleDrag =
              ruleMoves.length > 0
                ? () => {
                    const hiState: FitchDragState = {
                      cells: curCells,
                      highlightIds: ruleMoves.map((m) => m.targetNodeId),
                    };
                    const specs = ruleMoves.map((m) =>
                      d
                        .dropTarget(
                          m.targetNodeId,
                          { cells: m.nextCells, highlightIds: [], commitReady: true },
                          { boundsState: hiState },
                        )
                        .withFloating(),
                    );
                    const far = d.fixed(hiState).onDrop(state).withFloating();
                    return d.closest(specs).withBranchTransition(160).whenFar(far);
                  }
                : undefined;

            ruleElements.push(
              <g
                id={ruleElemId}
                transform={translate(rx, ry)}
                dragologyOnDrag={ruleDrag}
                dragologyZIndex={draggedId === ruleElemId ? "/3" : undefined}
                style={ruleDrag ? { cursor: "grab" } : { opacity: 0.55 }}
              >
                <rect
                  x={-4}
                  y={-13}
                  width={268}
                  height={22}
                  rx={3}
                  fill="transparent"
                />
                <text
                  x={0}
                  y={2}
                  fontSize={14.5}
                  fontFamily='"STIX Two Math", "STIX Two Text", serif'
                  fill={rule.from_subproof ? pal.proved : pal.muted}
                  pointerEvents="none"
                >
                  {rule.from_subproof ? `§ ${rule.label}` : rule.label}
                </text>
              </g>,
            );
          });
          cursorY += Math.ceil(rules.length / 2) * 27 + 14;
        }

        // 2. Separate Flagged Domain Variables (`[a, b ∈ ℤ]`) at head of outer Fitch bar
        const domainCells = curCells.filter((c) => c.role === "domain" && c.domain);
        const visEntries: { cell: SheetCell; fullIdx: number }[] = [];
        curCells.forEach((c, fullIdx) => {
          if (c.role !== "domain") visEntries.push({ cell: c, fullIdx });
        });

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
              x={NUM_COL_W + 14}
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

        // 3. Layout each visible Fitch row (`{ w, asc, desc, draw }`)
        const rowMetrics: {
          topY: number;
          baselineY: number;
          bottomY: number;
          formulaX: number;
          formulaRightX: number;
        }[] = [];
        const rowElements: Svgx[] = [];

        visEntries.forEach(({ cell, fullIdx }, visIdx) => {
          const introAction = computeRootConnectiveAction(curCells, fullIdx);
          const isOpen = isCellOpenHole(cell);
          const formulaX = NUM_COL_W + 10 + cell.depth * BAR_INDENT + FORMULA_PAD_L;

          const box = layoutMathBox(
            cell.math_json,
            [],
            {
              cellId: cell.id,
              fontSize: FONT_SIZE,
              inkColor:
                cell.status === "refuted"
                  ? pal.refuted
                  : isOpen
                    ? pal.ink
                    : pal.ink,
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
                    setState(nextState, { transition: 260 });
                    onCommitCells(introAction.nextCells);
                  }
                : null,
            },
            0,
          );

          const rowTop = cursorY;
          const asc = Math.max(17, box.asc);
          const desc = Math.max(9, box.desc);
          const baselineY = rowTop + asc + 6;
          const rowBottom = baselineY + desc + 10;

          let curX = formulaX;
          const prefixEls: Svgx[] = [];
          if (isOpen) {
            prefixEls.push(
              <text
                dragologyKey="turnstile"
                x={curX}
                y={baselineY}
                fontSize={17}
                fontFamily='"STIX Two Math", serif'
                fill={pal.hole}
                pointerEvents="none"
              >
                ⊢
              </text>,
            );
            curX += 18;
          } else if (cell.label && cell.role !== "goal") {
            const lblStr = `${cell.label} :`;
            prefixEls.push(
              <text
                dragologyKey="lbl"
                x={curX}
                y={baselineY}
                fontSize={15.5}
                fontStyle="italic"
                fontFamily='"STIX Two Text", serif'
                fill={pal.faint}
                pointerEvents="none"
              >
                {lblStr}
              </text>,
            );
            curX += lblStr.length * 8.4 + 10;
          }

          // Justification text on right flush tabular column
          let justText = cell.rule === "Hypothesis" ? "Hyp" : cell.rule;
          if (cell.refs.length > 0 && !isOpen) {
            justText = `${justText} ${cell.refs.join(", ")}`;
          }
          if (isOpen) {
            justText = searchingHole ? "…" : "?";
          }

          const diagErr = diagByCell.get(cell.id) || cell.scope_error;

          rowElements.push(
            <g
              id={`row-${cell.id}`}
              onDoubleClick={() => onEditCellInline(cell)}
            >
              {/* Line numeral */}
              <text
                x={NUM_COL_W - 4}
                y={baselineY}
                textAnchor="end"
                fontSize={13.5}
                fontFamily='"STIX Two Text", serif'
                fill={pal.faint}
                pointerEvents="none"
              >
                {visIdx + 1}
              </text>

              {prefixEls}

              {/* Recursive 2D SVG math formula */}
              {box.draw(curX, baselineY)}

              {/* Flush justification column */}
              <g
                transform={translate(JUST_COL_X, baselineY)}
                onClick={
                  isOpen
                    ? (e) => {
                        e.stopPropagation();
                        onSearchHole(cell);
                      }
                    : () => onEditCellInline(cell)
                }
                style={{ cursor: "pointer" }}
              >
                <text
                  x={0}
                  y={0}
                  fontSize={isOpen ? 16.5 : 14.5}
                  fontStyle={isOpen ? "italic" : "normal"}
                  fontFamily='"STIX Two Text", serif'
                  fill={
                    diagErr
                      ? pal.refuted
                      : isOpen
                        ? pal.hole
                        : cell.status === "proved"
                          ? pal.proved
                          : pal.muted
                  }
                >
                  {justText}
                </text>
              </g>
            </g>,
          );

          rowMetrics.push({
            topY: rowTop,
            baselineY,
            bottomY: rowBottom,
            formulaX,
            formulaRightX: curX + box.w,
          });
          cursorY = rowBottom;
        });

        // 4. Draw Continuous Unbroken Monochrome Vertical Fitch Scope Bars + Horizontal Assumption Shelves
        const barElements: Svgx[] = [];
        const spans = computeFitchBarSpans(visEntries.map((e) => e.cell));
        spans.forEach((sp, sIdx) => {
          const barX = NUM_COL_W + 10 + sp.depth * BAR_INDENT;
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
              strokeWidth={1.15}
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
                strokeWidth={1.15}
                pointerEvents="none"
              />,
            );
          }
        });

        return (
          <g>
            {ruleElements}
            {headerElements}
            {barElements}
            {rowElements}
          </g>
        );
      },
    [cells, rules, pal, diagByCell, searchingHole, onCommitCells, onEditCellInline, onSearchHole],
  );

  return (
    <div className="fitch-stage-wrap">
      <DraggableRenderer
        draggable={draggable}
        state={controlledState}
        onDropState={(next) => {
          if (next.commitReady) {
            onCommitCells(next.cells);
          }
        }}
        width={STAGE_WIDTH}
        height={stageHeight}
      />
    </div>
  );
}

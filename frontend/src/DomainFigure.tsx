import {
  and,
  type Draggable,
  DraggableRenderer,
  inOrder,
  param,
  translate,
} from "dragology";
import React, { useMemo, useState } from "react";
import { evalMathJsonReal, evalRelationMargin, unwrapMathJson } from "./mathEngine";
import type { DomainSpec, MathJson, PlotSeriesSpec, SheetData } from "./types";

export interface WitnessPointState {
  x: number;
  y: number;
}

interface QuadRect {
  x0: number;
  y0: number;
  x1: number;
  y1: number;
  status: "holds" | "violated" | "outside_hyp";
}

function hexWithAlpha(hex: string, alpha: number): string {
  const clean = hex.replace("#", "");
  if (clean.length !== 6) return `rgba(37, 99, 235, ${alpha})`;
  const r = parseInt(clean.slice(0, 2), 16);
  const g = parseInt(clean.slice(2, 4), 16);
  const b = parseInt(clean.slice(4, 6), 16);
  return `rgba(${r}, ${g}, ${b}, ${alpha})`;
}

/**
 * Desmos-style adaptive 2D quadtree subdivision over `(x, y)` intersecting toggled
 * hypothesis rows `hyps` and evaluating toggled target claim/goal rows `claims`.
 */
function buildDomainQuadtree(
  hyps: MathJson[],
  claims: MathJson[],
  varX: string,
  varY: string,
  loX: number,
  hiX: number,
  loY: number,
  hiY: number,
  maxDepth = 5,
): QuadRect[] {
  const out: QuadRect[] = [];
  const evalAt = (xv: number, yv: number): "holds" | "violated" | "outside_hyp" | null => {
    const env = { [varX]: xv, [varY]: yv };
    for (const h of hyps) {
      const hm = evalRelationMargin(h, env);
      if (hm && !hm.holds) return "outside_hyp";
    }
    if (claims.length === 0) return "holds";
    let anyEval = false;
    for (const c of claims) {
      const cm = evalRelationMargin(c, env);
      if (cm) {
        anyEval = true;
        if (!cm.holds) return "violated";
      }
    }
    return anyEval ? "holds" : null;
  };

  const subdivide = (x0: number, y0: number, x1: number, y1: number, depth: number) => {
    const xm = 0.5 * (x0 + x1);
    const ym = 0.5 * (y0 + y1);
    const samples = [
      evalAt(x0, y0),
      evalAt(x1, y0),
      evalAt(x0, y1),
      evalAt(x1, y1),
      evalAt(xm, ym),
    ];
    if (samples.some((s) => s === null)) return;
    const first = samples[0]!;
    const uniform = samples.every((s) => s === first);
    if (uniform && depth >= 2) {
      out.push({ x0, y0, x1, y1, status: first });
      return;
    }
    if (depth >= maxDepth) {
      out.push({ x0, y0, x1, y1, status: samples[4]! });
      return;
    }
    subdivide(x0, y0, xm, ym, depth + 1);
    subdivide(xm, y0, x1, ym, depth + 1);
    subdivide(x0, ym, xm, y1, depth + 1);
    subdivide(xm, ym, x1, y1, depth + 1);
  };

  subdivide(loX, loY, hiX, hiY, 0);
  return out;
}

/** Desmos-style adaptive 1D curve sampler with discontinuity splitting. */
function sampleAdaptive1D(
  fn: (x: number) => number | null,
  loX: number,
  hiX: number,
): [number, number][][] {
  const segments: [number, number][][] = [];
  let current: [number, number][] = [];

  const pushPt = (x: number, y: number | null) => {
    if (y === null || !Number.isFinite(y) || Math.abs(y) > 1e5) {
      if (current.length >= 2) segments.push(current);
      current = [];
      return;
    }
    current.push([x, y]);
  };

  const coarseN = 24;
  const dx = (hiX - loX) / coarseN;

  const refine = (x0: number, y0: number, x1: number, y1: number, depth: number) => {
    const xm = 0.5 * (x0 + x1);
    const ym = fn(xm);
    if (ym === null || !Number.isFinite(ym)) {
      pushPt(xm, null);
      return;
    }
    const yMidLinear = 0.5 * (y0 + y1);
    const dev = Math.abs(ym - yMidLinear);
    const spanY = Math.abs(y1 - y0) + 1;
    if (depth < 6 && dev > 0.015 * spanY) {
      if (depth >= 5 && Math.abs(y1 - y0) > 50 * Math.abs(x1 - x0)) {
        pushPt(xm, null);
        return;
      }
      refine(x0, y0, xm, ym, depth + 1);
      pushPt(xm, ym);
      refine(xm, ym, x1, y1, depth + 1);
    }
  };

  let prevX = loX;
  let prevY = fn(loX);
  pushPt(prevX, prevY);

  for (let i = 1; i <= coarseN; i++) {
    const nextX = loX + i * dx;
    const nextY = fn(nextX);
    if (prevY !== null && nextY !== null && Number.isFinite(prevY) && Number.isFinite(nextY)) {
      refine(prevX, prevY, nextX, nextY, 0);
    }
    pushPt(nextX, nextY);
    prevX = nextX;
    prevY = nextY;
  }
  if (current.length >= 2) segments.push(current);
  return segments;
}

function unwrapQuantifiedBody(n: MathJson): MathJson {
  const nu = unwrapMathJson(n);
  if (Array.isArray(nu) && unwrapMathJson(nu[0]) === "Not" && nu.length === 2) {
    const inner = unwrapMathJson(nu[1]);
    if (Array.isArray(inner) && unwrapMathJson(inner[0]) === "ForAll" && inner.length === 3) {
      return unwrapQuantifiedBody(inner[2]);
    }
  }
  if (Array.isArray(nu) && unwrapMathJson(nu[0]) === "ForAll" && nu.length === 3) {
    return unwrapQuantifiedBody(nu[2]);
  }
  return nu;
}

export interface DomainFigureProps {
  sheet: SheetData;
  fallbackExpression: string;
  witness: WitnessPointState;
  onWitnessChange: (next: WitnessPointState) => void;
  darkMode: boolean;
}

const FIG_W = 288;
const FIG_H = 224;
const PAD = 22;

export function DomainFigure({
  sheet,
  witness,
  onWitnessChange,
  darkMode,
}: DomainFigureProps) {
  const [selectedWorldIdx, setSelectedWorldIdx] = useState<number>(0);
  const rawDomains: DomainSpec[] = sheet.plot_specs.domains;
  const activeSeries: PlotSeriesSpec[] = sheet.plot_specs.series;

  const ink = darkMode ? "#dddddd" : "#111111";
  const faint = darkMode ? "#6c6a63" : "#8a8880";
  const axisStroke = darkMode ? "rgba(221,221,221,0.28)" : "rgba(17,17,17,0.26)";
  const violatedFill = darkMode ? "rgba(248, 113, 113, 0.24)" : "rgba(153, 38, 31, 0.15)";
  const outsideHypFill = darkMode ? "rgba(221,221,221,0.025)" : "rgba(17,17,17,0.025)";
  const curveErr = darkMode ? "#fca5a5" : "#99261f";

  const fallbackTargetMj: MathJson = useMemo(() => {
    if (activeSeries.length > 0) return activeSeries[activeSeries.length - 1].math_json;
    const quantCell =
      sheet.cells.find((c) => c.role === "goal" && c.math_json !== "Nothing") ??
      sheet.cells.find((c) => (c.role === "claim" || c.role === "let") && c.math_json !== "Nothing");
    return quantCell ? quantCell.math_json : sheet.goal_math_json;
  }, [activeSeries, sheet]);

  const numericDomains: DomainSpec[] = useMemo(() => {
    const num = rawDomains.filter((d) => d.sort !== "Booleans");
    if (num.length > 0) return num;
    const u = unwrapMathJson(fallbackTargetMj);
    const extractForAll = (n: MathJson): DomainSpec[] => {
      const nu = unwrapMathJson(n);
      if (!Array.isArray(nu)) return [];
      const h = String(unwrapMathJson(nu[0]));
      if (h === "Not" && nu.length === 2) return extractForAll(nu[1]);
      if (h === "ForAll" && nu.length === 3) {
        const b = unwrapMathJson(nu[1]);
        const out: DomainSpec[] = [];
        const addEl = (el: MathJson) => {
          const eu = unwrapMathJson(el);
          if (Array.isArray(eu) && unwrapMathJson(eu[0]) === "Element" && eu.length === 3) {
            const v = String(unwrapMathJson(eu[1]));
            const sort = String(unwrapMathJson(eu[2]));
            if (sort === "Booleans") return;
            const isNat = sort === "NaturalNumbers";
            out.push({
              var: v,
              sort,
              lo: isNat ? 0 : -4,
              hi: isNat ? (v === "n" ? 44 : 8) : 4,
              num_items: 9,
            });
          }
        };
        if (Array.isArray(b) && unwrapMathJson(b[0]) === "Tuple") {
          b.slice(1).forEach(addEl);
        } else {
          addEl(b);
        }
        return out;
      }
      return [];
    };
    return extractForAll(u);
  }, [rawDomains, fallbackTargetMj]);

  const boolDomains: DomainSpec[] = useMemo(
    () => rawDomains.filter((d) => d.sort === "Booleans"),
    [rawDomains],
  );

  // --- CASE A: 2D Numeric Domain Plane `(varX, varY)` with Per-Row Quadtree Probe & `d.vary` Witness ---
  if (numericDomains.length >= 2) {
    const domX = numericDomains[0];
    const domY = numericDomains[1];
    const loX = domX.lo;
    const hiX = domX.hi;
    const loY = domY.lo;
    const hiY = domY.hi;
    const innerW = FIG_W - 2 * PAD;
    const innerH = FIG_H - 2 * PAD;

    const toPxX = (vx: number) => PAD + ((vx - loX) / (hiX - loX)) * innerW;
    const toPxY = (vy: number) => PAD + innerH - ((vy - loY) / (hiY - loY)) * innerH;

    const toggledHyps = activeSeries.filter((s) => s.role === "hypothesis").map((s) => s.math_json);
    const toggledClaims = activeSeries
      .filter((s) => s.role !== "hypothesis")
      .map((s) => s.math_json);
    const primaryColor =
      activeSeries.find((s) => s.role !== "hypothesis")?.color ??
      activeSeries[0]?.color ??
      (darkMode ? "#6ee7b7" : "#1b5e43");
    const holdsFill = hexWithAlpha(primaryColor, darkMode ? 0.13 : 0.09);

    const quads = buildDomainQuadtree(
      toggledHyps,
      toggledClaims.length > 0 ? toggledClaims : [fallbackTargetMj],
      domX.var,
      domY.var,
      loX,
      hiX,
      loY,
      hiY,
      5,
    );

    const clampedState: WitnessPointState = {
      x: Math.max(loX, Math.min(hiX, witness.x)),
      y: Math.max(loY, Math.min(hiY, witness.y)),
    };

    const snapX =
      domX.sort === "Integers" || domX.sort === "NaturalNumbers"
        ? Math.round(clampedState.x)
        : Number(clampedState.x.toFixed(2));
    const snapY =
      domY.sort === "Integers" || domY.sort === "NaturalNumbers"
        ? Math.round(clampedState.y)
        : Number(clampedState.y.toFixed(2));

    const targetProbeMj = toggledClaims[toggledClaims.length - 1] ?? fallbackTargetMj;
    const evalReadout = evalRelationMargin(targetProbeMj, {
      [domX.var]: snapX,
      [domY.var]: snapY,
    });

    const planeDraggable: Draggable<WitnessPointState> = ({ state, d }) => {
      const wx = toPxX(state.x);
      const wy = toPxY(state.y);
      return (
        <g>
          {quads.map((q, idx) => {
            const x = toPxX(q.x0);
            const y = toPxY(q.y1);
            const w = Math.max(0.5, toPxX(q.x1) - x);
            const h = Math.max(0.5, toPxY(q.y0) - y);
            const fill =
              q.status === "violated"
                ? violatedFill
                : q.status === "outside_hyp"
                  ? outsideHypFill
                  : holdsFill;
            return (
              <rect
                dragologyKey={`quad-${idx}`}
                x={x}
                y={y}
                width={w + 0.35}
                height={h + 0.35}
                fill={fill}
                pointerEvents="none"
              />
            );
          })}

          {loX <= 0 && hiX >= 0 && (
            <line
              x1={toPxX(0)}
              y1={PAD}
              x2={toPxX(0)}
              y2={PAD + innerH}
              stroke={axisStroke}
              strokeWidth={1}
              pointerEvents="none"
            />
          )}
          {loY <= 0 && hiY >= 0 && (
            <line
              x1={PAD}
              y1={toPxY(0)}
              x2={PAD + innerW}
              y2={toPxY(0)}
              stroke={axisStroke}
              strokeWidth={1}
              pointerEvents="none"
            />
          )}

          <text
            x={PAD + innerW + 5}
            y={loY <= 0 && hiY >= 0 ? toPxY(0) + 4 : PAD + innerH}
            fontSize={13}
            fontStyle="italic"
            fontFamily='"STIX Two Text", serif'
            fill={faint}
            pointerEvents="none"
          >
            {domX.var}
          </text>
          <text
            x={loX <= 0 && hiX >= 0 ? toPxX(0) - 4 : PAD}
            y={PAD - 7}
            textAnchor="middle"
            fontSize={13}
            fontStyle="italic"
            fontFamily='"STIX Two Text", serif'
            fill={faint}
            pointerEvents="none"
          >
            {domY.var}
          </text>

          <g
            id="witness-pt-2d"
            transform={translate(wx, wy)}
            dragologyOnDrag={() =>
              d.vary(state, [param("x"), param("y")], {
                constraint: (s) =>
                  and(...inOrder([loX, s.x, hiX]), ...inOrder([loY, s.y, hiY])),
              })
            }
            style={{ cursor: "grab" }}
          >
            <circle r={13} fill="transparent" />
            <circle r={5} fill={evalReadout && !evalReadout.holds ? curveErr : ink} />
          </g>
        </g>
      );
    };

    return (
      <div className="margin-section domain-stage-wrap">
        <div className="margin-label">
          Domain ({domX.var}, {domY.var}) ∈ [{loX}, {hiX}] × [{loY}, {hiY}]
        </div>
        <DraggableRenderer
          draggable={planeDraggable}
          state={clampedState}
          onDragState={onWitnessChange}
          onDropState={onWitnessChange}
          width={FIG_W}
          height={FIG_H}
        />
        <div className="witness-readout">
          ({domX.var} = {snapX}, {domY.var} = {snapY})
          {evalReadout && (
            <span>
              {" "}
              ⇒ {Number(evalReadout.lhs.toFixed(3))}{" "}
              {evalReadout.holds ? evalReadout.op : `¬${evalReadout.op}`}{" "}
              {Number(evalReadout.rhs.toFixed(3))}
            </span>
          )}
        </div>
      </div>
    );
  }

  // --- CASE B: 1D Numeric Adaptive Curves for All Toggled Fitch Rows + `d.vary` Witness ---
  if (numericDomains.length === 1) {
    const dom = numericDomains[0];
    const loX = dom.lo;
    const hiX = Math.max(dom.lo + 2, dom.hi);
    const innerW = FIG_W - 2 * PAD;
    const innerH = FIG_H - 2 * PAD;

    const seriesToPlot =
      activeSeries.length > 0
        ? activeSeries
        : [
            {
              cell_id: "goal",
              role: "goal" as const,
              label: "goal",
              color: darkMode ? "#93c5fd" : "#2563eb",
              math_json: fallbackTargetMj,
              counterexample: null,
              witness: null,
            },
          ];

    const curveBundles: {
      id: string;
      color: string;
      dashed: boolean;
      segs: [number, number][][];
      evalFn: (xv: number) => number | null;
    }[] = [];

    seriesToPlot.forEach((s) => {
      const bodyU = unwrapQuantifiedBody(s.math_json);
      if (
        Array.isArray(bodyU) &&
        ["Equal", "LessEqual", "GreaterEqual", "Less", "Greater", "Divides"].includes(
          String(unwrapMathJson(bodyU[0])),
        ) &&
        bodyU.length === 3
      ) {
        const fnL = (xv: number) => {
          const v = evalMathJsonReal(bodyU[1], { [dom.var]: xv, x: xv });
          return typeof v === "number" ? v : null;
        };
        const fnR = (xv: number) => {
          const v = evalMathJsonReal(bodyU[2], { [dom.var]: xv, x: xv });
          return typeof v === "number" ? v : null;
        };
        curveBundles.push({
          id: `${s.cell_id}-l`,
          color: s.color,
          dashed: false,
          segs: sampleAdaptive1D(fnL, loX, hiX),
          evalFn: fnL,
        });
        curveBundles.push({
          id: `${s.cell_id}-r`,
          color: s.color,
          dashed: true,
          segs: sampleAdaptive1D(fnR, loX, hiX),
          evalFn: fnR,
        });
      } else {
        const fn = (xv: number) => {
          const v = evalMathJsonReal(bodyU, { [dom.var]: xv, x: xv });
          return typeof v === "number" ? v : null;
        };
        curveBundles.push({
          id: `${s.cell_id}-v`,
          color: s.color,
          dashed: false,
          segs: sampleAdaptive1D(fn, loX, hiX),
          evalFn: fn,
        });
      }
    });

    let yMin = Infinity;
    let yMax = -Infinity;
    for (const b of curveBundles) {
      for (const seg of b.segs) {
        for (const [, yv] of seg) {
          yMin = Math.min(yMin, yv);
          yMax = Math.max(yMax, yv);
        }
      }
    }
    if (!Number.isFinite(yMin) || !Number.isFinite(yMax) || Math.abs(yMax - yMin) < 1e-6) {
      yMin = -2;
      yMax = 10;
    } else {
      const padY = 0.12 * (yMax - yMin);
      yMin -= padY;
      yMax += padY;
    }

    const toPxX = (vx: number) => PAD + ((vx - loX) / (hiX - loX)) * innerW;
    const toPxY = (vy: number) => PAD + innerH - ((vy - yMin) / (yMax - yMin)) * innerH;

    const toPathD = (segs: [number, number][][]) =>
      segs
        .map((seg) =>
          seg
            .map(([px, py], i) => `${i === 0 ? "M" : "L"} ${toPxX(px).toFixed(1)} ${toPxY(py).toFixed(1)}`)
            .join(" "),
        )
        .join(" ");

    const clamped1D: WitnessPointState = {
      x: Math.max(loX, Math.min(hiX, witness.x)),
      y: 0,
    };
    const snapX =
      dom.sort === "NaturalNumbers" || dom.sort === "Integers"
        ? Math.round(clamped1D.x)
        : Number(clamped1D.x.toFixed(2));
    const primaryEval = curveBundles[0]?.evalFn(snapX) ?? null;

    const curveDraggable: Draggable<WitnessPointState> = ({ state, d }) => {
      const wx = toPxX(state.x);
      const wyVal = curveBundles[0]?.evalFn(state.x) ?? 0;
      const wy = toPxY(Math.max(yMin, Math.min(yMax, wyVal)));
      return (
        <g>
          {loX <= 0 && hiX >= 0 && (
            <line
              x1={toPxX(0)}
              y1={PAD}
              x2={toPxX(0)}
              y2={PAD + innerH}
              stroke={axisStroke}
              strokeWidth={1}
            />
          )}
          {yMin <= 0 && yMax >= 0 && (
            <line
              x1={PAD}
              y1={toPxY(0)}
              x2={PAD + innerW}
              y2={toPxY(0)}
              stroke={axisStroke}
              strokeWidth={1}
            />
          )}
          {curveBundles.map((b) => (
            <path
              dragologyKey={`curve-${b.id}`}
              d={toPathD(b.segs)}
              fill="none"
              stroke={b.color}
              strokeWidth={1.65}
              strokeDasharray={b.dashed ? "4 3" : undefined}
            />
          ))}
          <g
            id="witness-pt-1d"
            transform={translate(wx, wy)}
            dragologyOnDrag={() =>
              d.vary(state, param("x"), {
                constraint: (s) => inOrder([loX, s.x, hiX]),
              })
            }
            style={{ cursor: "ew-resize" }}
          >
            <circle r={13} fill="transparent" />
            <circle r={4.8} fill={ink} />
          </g>
        </g>
      );
    };

    return (
      <div className="margin-section domain-stage-wrap">
        <div className="margin-label">
          Domain {dom.var} ∈ [{loX}, {hiX}]
        </div>
        <DraggableRenderer
          draggable={curveDraggable}
          state={clamped1D}
          onDragState={onWitnessChange}
          onDropState={onWitnessChange}
          width={FIG_W}
          height={FIG_H}
        />
        <div className="witness-readout">
          {dom.var} = {snapX}
          {primaryEval !== null && <span> ⇒ {Number(primaryEval.toFixed(3))}</span>}
        </div>
      </div>
    );
  }

  // --- CASE C: Boolean Propositional Truth-World Grid (`{0, 1}^k` over `[P, Q, R : Prop]`) ---
  if (boolDomains.length > 0) {
    const vars = boolDomains.slice(0, 3).map((d) => d.var);
    const numWorlds = 1 << vars.length;
    const toggledHyps = activeSeries.filter((s) => s.role === "hypothesis");
    const toggledClaims = activeSeries.filter((s) => s.role !== "hypothesis");
    const primaryColor =
      toggledClaims[0]?.color ?? toggledHyps[0]?.color ?? (darkMode ? "#6ee7b7" : "#1b5e43");

    const worlds = Array.from({ length: numWorlds }, (_, mask) => {
      const env: Record<string, boolean> = {};
      vars.forEach((v, bit) => {
        env[v] = Boolean((mask >> (vars.length - 1 - bit)) & 1);
      });
      const gammaHolds = toggledHyps.every((h) => evalMathJsonReal(h.math_json, env) !== false);
      const claimsHold = toggledClaims.every((c) => evalMathJsonReal(c.math_json, env) !== false);
      return { mask, env, gammaHolds, claimsHold };
    });

    const cols = vars.length === 1 ? 2 : vars.length === 2 ? 2 : 4;
    const activeWorld = worlds[selectedWorldIdx % worlds.length] ?? worlds[0];

    return (
      <div className="margin-section">
        <div className="margin-label">
          Truth Worlds ({vars.join(", ")} : Prop)
        </div>
        <div
          style={{
            display: "grid",
            gridTemplateColumns: `repeat(${cols}, 1fr)`,
            gap: "0.38rem",
            marginTop: "0.45rem",
          }}
        >
          {worlds.map((w, idx) => {
            const bg = !w.gammaHolds
              ? outsideHypFill
              : w.claimsHold
                ? hexWithAlpha(primaryColor, darkMode ? 0.18 : 0.12)
                : violatedFill;
            const label = vars.map((v) => (w.env[v] ? v : `¬${v}`)).join(" ");
            return (
              <button
                key={w.mask}
                type="button"
                onClick={() => setSelectedWorldIdx(idx)}
                style={{
                  padding: "0.42rem 0.35rem",
                  borderRadius: "3px",
                  background: bg,
                  fontFamily: "var(--font-math)",
                  fontSize: "0.86rem",
                  color: !w.gammaHolds ? "var(--ink-faint)" : "var(--ink)",
                  cursor: "pointer",
                  outline:
                    idx === selectedWorldIdx % worlds.length
                      ? `1px solid ${primaryColor}`
                      : "none",
                }}
              >
                {label}
              </button>
            );
          })}
        </div>
        {activeWorld && (
          <div className="witness-readout" style={{ fontSize: "0.88rem" }}>
            {vars.map((v) => `${v}=${activeWorld.env[v] ? "⊤" : "⊥"}`).join(", ")} ·{" "}
            {!activeWorld.gammaHolds
              ? "excluded by hypotheses"
              : activeWorld.claimsHold
                ? "toggled obligations hold"
                : "counterexample world"}
          </div>
        )}
      </div>
    );
  }

  return null;
}

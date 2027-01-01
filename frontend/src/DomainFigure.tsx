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
import type { DomainSpec, MathJson, PlotSeriesSpec, SheetCell, SheetData } from "./types";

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
 * Evaluate sequential `let` bindings from `cells` into `baseEnv` so user-defined auxiliary
 * expressions (`s := (a - b)^2`) compose into downstream rows & plots like Desmos.
 */
function extendEnvWithLets(
  baseEnv: Record<string, number | boolean>,
  letCells: SheetCell[],
): Record<string, number | boolean> {
  if (letCells.length === 0) return baseEnv;
  const env: Record<string, number | boolean> = { ...baseEnv };
  for (const lc of letCells) {
    if (!lc.label || lc.math_json === "Nothing") continue;
    const v = evalMathJsonReal(lc.math_json, env);
    if (v !== null) {
      env[lc.label] = v;
    }
  }
  return env;
}

/**
 * Desmos-style adaptive 2D quadtree subdivision over `(varX, varY)` under shared environment `fixedEnv`
 * (including any 3rd+ slider parameters, Boolean flags, and `let` definitions).
 */
function buildDomainQuadtree(
  hyps: MathJson[],
  claims: MathJson[],
  letCells: SheetCell[],
  fixedEnv: Record<string, number | boolean>,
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
    const env = extendEnvWithLets({ ...fixedEnv, [varX]: xv, [varY]: yv }, letCells);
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
    if (y === null || !Number.isFinite(y) || Math.abs(y) > 1e6) {
      if (current.length >= 2) segments.push(current);
      current = [];
      return;
    }
    current.push([x, y]);
  };

  const coarseN = 28;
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
    return unwrapQuantifiedBody(nu[1]);
  }
  if (
    Array.isArray(nu) &&
    (unwrapMathJson(nu[0]) === "ForAll" || unwrapMathJson(nu[0]) === "Exists") &&
    nu.length === 3
  ) {
    return unwrapQuantifiedBody(nu[2]);
  }
  return nu;
}

function extractQuantifiedDomains(n: MathJson): DomainSpec[] {
  const nu = unwrapMathJson(n);
  if (!Array.isArray(nu)) return [];
  const h = String(unwrapMathJson(nu[0]));
  if (h === "Not" && nu.length === 2) return extractQuantifiedDomains(nu[1]);
  if ((h === "ForAll" || h === "Exists") && nu.length === 3) {
    const b = unwrapMathJson(nu[1]);
    const out: DomainSpec[] = [];
    const addEl = (el: MathJson) => {
      const eu = unwrapMathJson(el);
      if (Array.isArray(eu) && unwrapMathJson(eu[0]) === "Element" && eu.length === 3) {
        const v = String(unwrapMathJson(eu[1]));
        const sort = String(unwrapMathJson(eu[2]));
        const isNat = sort === "NaturalNumbers";
        out.push({
          var: v,
          sort,
          lo: isNat ? 0 : -6,
          hi: isNat ? 12 : 6,
          num_items: 13,
        });
      }
    };
    if (Array.isArray(b) && unwrapMathJson(b[0]) === "Tuple") {
      b.slice(1).forEach(addEl);
    } else {
      addEl(b);
    }
    return [...out, ...extractQuantifiedDomains(nu[2])];
  }
  return [];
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
  const [zoomScale, setZoomScale] = useState<number>(1);
  const [axisIdxPair, setAxisIdxPair] = useState<[number, number]>([0, 1]);
  const [extraParams, setExtraParams] = useState<Record<string, number>>({});

  const rawDomains: DomainSpec[] = sheet.plot_specs.domains;
  const activeSeries: PlotSeriesSpec[] = sheet.plot_specs.series;
  const letCells = useMemo(
    () => sheet.cells.filter((c) => c.role === "let" && c.label),
    [sheet.cells],
  );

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

  // Unified scope variable table: flagged domains U quantified binders across active rows
  const allDomains: DomainSpec[] = useMemo(() => {
    const byVar = new Map<string, DomainSpec>();
    for (const d of rawDomains) byVar.set(d.var, d);
    for (const qd of extractQuantifiedDomains(fallbackTargetMj)) {
      if (!byVar.has(qd.var)) byVar.set(qd.var, qd);
    }
    for (const s of activeSeries) {
      for (const qd of extractQuantifiedDomains(s.math_json)) {
        if (!byVar.has(qd.var)) byVar.set(qd.var, qd);
      }
    }
    return Array.from(byVar.values());
  }, [rawDomains, fallbackTargetMj, activeSeries]);

  const numericDomains = useMemo(
    () => allDomains.filter((d) => d.sort !== "Booleans"),
    [allDomains],
  );
  const boolDomains = useMemo(
    () => allDomains.filter((d) => d.sort === "Booleans"),
    [allDomains],
  );

  // Auto-expand initial range if any detected counterexample/witness lies outside default `[lo, hi]`
  const witnessBoundHint = useMemo(() => {
    let maxAbs = 0;
    for (const c of sheet.cells) {
      for (const rec of [c.counterexample, c.witness]) {
        if (!rec) continue;
        for (const valStr of Object.values(rec)) {
          const num = Number(valStr);
          if (Number.isFinite(num)) maxAbs = Math.max(maxAbs, Math.abs(num) + 4);
        }
      }
    }
    return maxAbs;
  }, [sheet.cells]);

  const zoomControls = (
    <span style={{ display: "inline-flex", gap: "0.35rem", marginLeft: "auto" }}>
      <button
        type="button"
        className="quiet-action"
        title="Zoom in domain"
        onClick={() => setZoomScale((z) => Math.max(0.25, z * 0.5))}
      >
        +
      </button>
      <button
        type="button"
        className="quiet-action"
        title="Zoom out domain"
        onClick={() => setZoomScale((z) => Math.min(16, z * 2))}
      >
        −
      </button>
      {zoomScale !== 1 && (
        <button
          type="button"
          className="quiet-action"
          title="Reset domain range"
          onClick={() => setZoomScale(1)}
        >
          1×
        </button>
      )}
    </span>
  );

  // --- Composable Multi-Variable Numeric Slice (>= 2 numeric variables: 2D viewport + sliders for remaining vars) ---
  if (numericDomains.length >= 2) {
    const ix = axisIdxPair[0] < numericDomains.length ? axisIdxPair[0] : 0;
    const iyRaw = axisIdxPair[1] < numericDomains.length ? axisIdxPair[1] : 1;
    const iy = iyRaw === ix ? (ix + 1) % numericDomains.length : iyRaw;
    const domX = numericDomains[ix];
    const domY = numericDomains[iy];
    const sliderDomains = numericDomains.filter((_, idx) => idx !== ix && idx !== iy);

    const scaleBounds = (dom: DomainSpec): [number, number] => {
      const baseSpan = Math.max(Math.abs(dom.hi - dom.lo), witnessBoundHint);
      if (dom.sort === "NaturalNumbers") {
        return [0, Math.max(2, Math.round(baseSpan * zoomScale))];
      }
      const half = Math.max(1, Number(((baseSpan * 0.5) * zoomScale).toFixed(2)));
      return [-half, half];
    };

    const [loX, hiX] = scaleBounds(domX);
    const [loY, hiY] = scaleBounds(domY);
    const innerW = FIG_W - 2 * PAD;
    const innerH = FIG_H - 2 * PAD;

    const toPxX = (vx: number) => PAD + ((vx - loX) / (hiX - loX)) * innerW;
    const toPxY = (vy: number) => PAD + innerH - ((vy - loY) / (hiY - loY)) * innerH;

    const fixedEnv: Record<string, number | boolean> = {};
    for (const sd of sliderDomains) {
      fixedEnv[sd.var] = extraParams[sd.var] ?? (sd.sort === "NaturalNumbers" ? 1 : 0);
    }
    for (const bd of boolDomains) {
      fixedEnv[bd.var] = true;
    }

    const toggledHyps = activeSeries
      .filter((s) => s.role === "hypothesis")
      .map((s) => unwrapQuantifiedBody(s.math_json));
    const toggledClaims = activeSeries
      .filter((s) => s.role !== "hypothesis" && s.role !== "let")
      .map((s) => unwrapQuantifiedBody(s.math_json));
    const primaryColor =
      activeSeries.find((s) => s.role !== "hypothesis")?.color ??
      activeSeries[0]?.color ??
      (darkMode ? "#6ee7b7" : "#1b5e43");
    const holdsFill = hexWithAlpha(primaryColor, darkMode ? 0.13 : 0.09);

    const quads = buildDomainQuadtree(
      toggledHyps,
      toggledClaims.length > 0 ? toggledClaims : [unwrapQuantifiedBody(fallbackTargetMj)],
      letCells,
      fixedEnv,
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

    const probeEnv = extendEnvWithLets(
      { ...fixedEnv, [domX.var]: snapX, [domY.var]: snapY },
      letCells,
    );
    const targetProbeMj =
      toggledClaims[toggledClaims.length - 1] ?? unwrapQuantifiedBody(fallbackTargetMj);
    const evalReadout = evalRelationMargin(targetProbeMj, probeEnv);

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
        <div
          className="margin-label"
          style={{ display: "flex", alignItems: "center", gap: "0.4rem" }}
        >
          <span>
            Domain ({domX.var}, {domY.var}) ∈ [{loX}, {hiX}] × [{loY}, {hiY}]
          </span>
          {zoomControls}
        </div>
        {numericDomains.length > 2 && (
          <div style={{ display: "flex", gap: "0.4rem", marginBottom: "0.35rem", flexWrap: "wrap" }}>
            {numericDomains.map((nd, idx) => (
              <button
                key={nd.var}
                type="button"
                className="quiet-action"
                style={{ fontWeight: idx === ix || idx === iy ? 600 : 400 }}
                onClick={() => setAxisIdxPair(([prevX]) => [prevX, idx])}
              >
                axis {nd.var}
              </button>
            ))}
          </div>
        )}
        <DraggableRenderer
          draggable={planeDraggable}
          state={clampedState}
          onDragState={onWitnessChange}
          onDropState={onWitnessChange}
          width={FIG_W}
          height={FIG_H}
        />
        {sliderDomains.map((sd) => {
          const [sLo, sHi] = scaleBounds(sd);
          const curVal = Number(fixedEnv[sd.var] ?? 0);
          return (
            <div
              key={sd.var}
              style={{
                display: "flex",
                alignItems: "center",
                gap: "0.45rem",
                fontSize: "0.84rem",
                marginTop: "0.25rem",
              }}
            >
              <span style={{ fontFamily: "var(--font-math)", minWidth: "3.2rem" }}>
                {sd.var} = {curVal}
              </span>
              <input
                type="range"
                min={sLo}
                max={sHi}
                step={sd.sort === "Integers" || sd.sort === "NaturalNumbers" ? 1 : 0.25}
                value={curVal}
                onChange={(e) =>
                  setExtraParams((p) => ({ ...p, [sd.var]: Number(e.target.value) }))
                }
                style={{ flex: 1 }}
              />
            </div>
          );
        })}
        <div className="witness-readout">
          ({domX.var} = {snapX}, {domY.var} = {snapY}
          {sliderDomains.map((sd) => `, ${sd.var} = ${fixedEnv[sd.var]}`).join("")})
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

  // --- Composable 1D Adaptive Curve Slice (all toggled rows + `let` bindings + dynamic zoom) ---
  if (numericDomains.length === 1) {
    const dom = numericDomains[0];
    const baseSpan = Math.max(Math.abs(dom.hi - dom.lo), witnessBoundHint, 8);
    const loX =
      dom.sort === "NaturalNumbers"
        ? 0
        : -Math.max(1, Number(((baseSpan * 0.5) * zoomScale).toFixed(2)));
    const hiX =
      dom.sort === "NaturalNumbers"
        ? Math.max(2, Math.round(baseSpan * zoomScale))
        : Math.max(1, Number(((baseSpan * 0.5) * zoomScale).toFixed(2)));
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
      const makeEnv = (xv: number) => extendEnvWithLets({ [dom.var]: xv, x: xv }, letCells);
      if (
        Array.isArray(bodyU) &&
        ["Equal", "LessEqual", "GreaterEqual", "Less", "Greater", "Divides"].includes(
          String(unwrapMathJson(bodyU[0])),
        ) &&
        bodyU.length === 3
      ) {
        const fnL = (xv: number) => {
          const v = evalMathJsonReal(bodyU[1], makeEnv(xv));
          return typeof v === "number" ? v : null;
        };
        const fnR = (xv: number) => {
          const v = evalMathJsonReal(bodyU[2], makeEnv(xv));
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
          const v = evalMathJsonReal(bodyU, makeEnv(xv));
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
        <div
          className="margin-label"
          style={{ display: "flex", alignItems: "center", gap: "0.4rem" }}
        >
          <span>
            Domain {dom.var} ∈ [{loX}, {hiX}]
          </span>
          {zoomControls}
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

  // --- Boolean Propositional Fiber `{0, 1}^k` Over All Toggled In-Scope Rows & `let` Definitions ---
  if (boolDomains.length > 0) {
    const vars = boolDomains.slice(0, 4).map((d) => d.var);
    const numWorlds = 1 << vars.length;
    const toggledHyps = activeSeries.filter((s) => s.role === "hypothesis");
    const toggledClaims = activeSeries.filter((s) => s.role !== "hypothesis");
    const primaryColor =
      toggledClaims[0]?.color ?? toggledHyps[0]?.color ?? (darkMode ? "#6ee7b7" : "#1b5e43");

    const worlds = Array.from({ length: numWorlds }, (_, mask) => {
      const baseEnv: Record<string, boolean | number> = {};
      vars.forEach((v, bit) => {
        baseEnv[v] = Boolean((mask >> (vars.length - 1 - bit)) & 1);
      });
      const env = extendEnvWithLets(baseEnv, letCells);
      const gammaHolds = toggledHyps.every((h) => evalMathJsonReal(h.math_json, env) !== false);
      const claimsHold = toggledClaims.every((c) => evalMathJsonReal(c.math_json, env) !== false);
      return { mask, env, gammaHolds, claimsHold };
    });

    const cols = vars.length <= 2 ? 2 : 4;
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

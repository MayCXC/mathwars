import {
  and,
  type Draggable,
  DraggableRenderer,
  inOrder,
  param,
  translate,
} from "dragology";
import React, { useMemo } from "react";
import { evalMathJsonReal, evalRelationMargin, unwrapMathJson } from "./mathEngine";
import type { DomainSpec, MathJson, SheetData } from "./types";

export interface WitnessPointState {
  x: number;
  y: number;
}

interface QuadRect {
  x0: number;
  y0: number;
  x1: number;
  y1: number;
  status: "holds" | "violated";
}

/**
 * Desmos-style adaptive 2D quadtree subdivision over `(x, y)` for implicit inequalities
 * (`engineering.desmos.com/articles/press-a-key-in-the-calculator/`): recursively subdivides
 * mixed-sign cells down to `maxDepth` so countermodel wedges render smoothly without uniform grid artifacts.
 */
function buildInequalityQuadtree(
  relNode: MathJson,
  varX: string,
  varY: string,
  loX: number,
  hiX: number,
  loY: number,
  hiY: number,
  maxDepth = 5,
): QuadRect[] {
  const out: QuadRect[] = [];
  const evalAt = (xv: number, yv: number): boolean | null => {
    const m = evalRelationMargin(relNode, { [varX]: xv, [varY]: yv });
    return m ? m.holds : null;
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
    const allTrue = samples.every((s) => s === true);
    const allFalse = samples.every((s) => s === false);
    if ((allTrue || allFalse) && depth >= 2) {
      out.push({ x0, y0, x1, y1, status: allTrue ? "holds" : "violated" });
      return;
    }
    if (depth >= maxDepth) {
      const center = samples[4];
      out.push({ x0, y0, x1, y1, status: center ? "holds" : "violated" });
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

/**
 * Desmos-style adaptive 1D curve sampler: recursively bisects non-collinear bends while
 * collapsing straight stretches and breaking paths across discontinuities.
 */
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
    // Check jump discontinuity vs smooth bend
    const yMidLinear = 0.5 * (y0 + y1);
    const dev = Math.abs(ym - yMidLinear);
    const spanY = Math.abs(y1 - y0) + 1;
    if (depth < 6 && dev > 0.015 * spanY) {
      if (depth >= 5 && Math.abs(y1 - y0) > 50 * Math.abs(x1 - x0)) {
        // Asymptote jump: break segment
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

export interface DomainFigureProps {
  sheet: SheetData;
  fallbackExpression: string;
  witness: WitnessPointState;
  onWitnessChange: (next: WitnessPointState) => void;
  darkMode: boolean;
}

const FIG_W = 284;
const FIG_H = 224;
const PAD = 22;

export function DomainFigure({
  sheet,
  witness,
  onWitnessChange,
  darkMode,
}: DomainFigureProps) {
  const domains: DomainSpec[] = sheet.plot_specs.domains;
  const ink = darkMode ? "#dddddd" : "#111111";
  const faint = darkMode ? "#6c6a63" : "#8a8880";
  const axisStroke = darkMode ? "rgba(221,221,221,0.28)" : "rgba(17,17,17,0.26)";
  const violatedFill = darkMode ? "rgba(248, 113, 113, 0.22)" : "rgba(153, 38, 31, 0.14)";
  const holdsFill = darkMode ? "rgba(110, 231, 183, 0.07)" : "rgba(27, 94, 67, 0.065)";
  const curveA = darkMode ? "#93c5fd" : "#1e3a8a";
  const curveB = darkMode ? "#fca5a5" : "#99261f";

  // Pick target MathJSON from active open goal or first quantitative claim
  const targetMj: MathJson = useMemo(() => {
    const quantCell =
      sheet.cells.find((c) => c.role === "goal" && c.math_json !== "Nothing") ??
      sheet.cells.find((c) => c.role in { claim: 1, let: 1 } && c.math_json !== "Nothing");
    return quantCell ? quantCell.math_json : sheet.goal_math_json;
  }, [sheet]);

  // Infer numeric variables even on categorical `¬(∀ a b : Int, 3ab ≤ a² + b²)` sequents!
  const effectiveDomains: DomainSpec[] = useMemo(() => {
    if (domains.length > 0) return domains;
    const u = unwrapMathJson(targetMj);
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
  }, [domains, targetMj]);

  if (effectiveDomains.length === 0) {
    return null;
  }

  // --- CASE A: 2D Domain Plane `(varX, varY)` with Quadtree Region & Draggable 2D Witness (`d.vary`) ---
  if (effectiveDomains.length >= 2) {
    const domX = effectiveDomains[0];
    const domY = effectiveDomains[1];
    const loX = domX.lo;
    const hiX = domX.hi;
    const loY = domY.lo;
    const hiY = domY.hi;
    const innerW = FIG_W - 2 * PAD;
    const innerH = FIG_H - 2 * PAD;

    const toPxX = (vx: number) => PAD + ((vx - loX) / (hiX - loX)) * innerW;
    const toPxY = (vy: number) => PAD + innerH - ((vy - loY) / (hiY - loY)) * innerH;

    const quads = buildInequalityQuadtree(
      targetMj,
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

    const snapX = domX.sort === "Integers" || domX.sort === "NaturalNumbers"
      ? Math.round(clampedState.x)
      : Number(clampedState.x.toFixed(2));
    const snapY = domY.sort === "Integers" || domY.sort === "NaturalNumbers"
      ? Math.round(clampedState.y)
      : Number(clampedState.y.toFixed(2));

    const evalReadout = evalRelationMargin(targetMj, {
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
            return (
              <rect
                dragologyKey={`quad-${idx}`}
                x={x}
                y={y}
                width={w + 0.35}
                height={h + 0.35}
                fill={q.status === "violated" ? violatedFill : holdsFill}
                pointerEvents="none"
              />
            );
          })}

          {/* Coordinate axes through (0, 0) */}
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

          {/* Axis labels */}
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

          {/* Draggable 2D witness point via Dragology `d.vary` */}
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
            <circle
              r={5}
              fill={evalReadout && !evalReadout.holds ? curveB : ink}
            />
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
              {evalReadout.holds ? evalReadout.op : `≰`}{" "}
              {Number(evalReadout.rhs.toFixed(3))}
            </span>
          )}
        </div>
      </div>
    );
  }

  // --- CASE B: 1D Adaptive Curve Plot (`varX`) with Draggable Domain Point (`d.vary`) ---
  const dom = effectiveDomains[0];
  const loX = dom.lo;
  const hiX = Math.max(dom.lo + 2, dom.hi);
  const innerW = FIG_W - 2 * PAD;
  const innerH = FIG_H - 2 * PAD;

  const u = unwrapMathJson(targetMj);
  let lhsNode: MathJson = targetMj;
  let rhsNode: MathJson | null = null;
  const unwrapQuant = (n: MathJson): MathJson => {
    const nu = unwrapMathJson(n);
    if (Array.isArray(nu) && unwrapMathJson(nu[0]) === "Not" && nu.length === 2) {
      return unwrapQuant(nu[1]);
    }
    if (Array.isArray(nu) && unwrapMathJson(nu[0]) === "ForAll" && nu.length === 3) {
      return unwrapQuant(nu[2]);
    }
    return nu;
  };
  const bodyU = unwrapQuant(u);
  if (
    Array.isArray(bodyU) &&
    ["Equal", "LessEqual", "GreaterEqual", "Less", "Greater", "Divides"].includes(
      String(unwrapMathJson(bodyU[0])),
    ) &&
    bodyU.length === 3
  ) {
    lhsNode = bodyU[1];
    rhsNode = bodyU[2];
  }

  const evalL = (xv: number): number | null => {
    const v = evalMathJsonReal(lhsNode, { [dom.var]: xv, x: xv });
    return typeof v === "number" ? v : null;
  };
  const evalR = (xv: number): number | null => {
    if (!rhsNode) return null;
    const v = evalMathJsonReal(rhsNode, { [dom.var]: xv, x: xv });
    return typeof v === "number" ? v : null;
  };

  const segsL = sampleAdaptive1D(evalL, loX, hiX);
  const segsR = rhsNode ? sampleAdaptive1D(evalR, loX, hiX) : [];

  let yMin = Infinity;
  let yMax = -Infinity;
  for (const seg of [...segsL, ...segsR]) {
    for (const [, yv] of seg) {
      yMin = Math.min(yMin, yv);
      yMax = Math.max(yMax, yv);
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
  const curL = evalL(snapX);
  const curR = evalR(snapX);

  const curveDraggable: Draggable<WitnessPointState> = ({ state, d }) => {
    const wx = toPxX(state.x);
    const wyVal = evalR(state.x) ?? evalL(state.x) ?? 0;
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
        <path d={toPathD(segsL)} fill="none" stroke={curveA} strokeWidth={1.6} />
        {segsR.length > 0 && (
          <path d={toPathD(segsR)} fill="none" stroke={curveB} strokeWidth={1.6} strokeDasharray="4 3" />
        )}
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
        {curL !== null && (
          <span>
            {" "}
            ⇒ {Number(curL.toFixed(3))}
            {curR !== null ? ` , ${Number(curR.toFixed(3))}` : ""}
          </span>
        )}
      </div>
    </div>
  );
}

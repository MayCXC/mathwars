import { type DragSpecBrand, type Svgx, translate } from "dragology";
import React from "react";
import { isAsciiAlpha } from "./formulaParser";
import { makeNodeId, unwrapMathJson } from "./mathEngine";
import type { MathJson } from "./types";

export interface MathBox {
  w: number;
  asc: number;
  desc: number;
  draw: (x: number, y: number) => Svgx;
}

export interface MathLayoutCtx {
  cellId: string;
  fontSize: number;
  inkColor: string;
  mutedColor: string;
  linkWashColor: string;
  linkInkColor: string;
  highlightedIds: Set<string>;
  draggedId: string | null;
  getDragSpec?: (nodeId: string, path: number[], rawNode: MathJson) => (() => DragSpecBrand) | undefined;
  rootConnectiveAction?: (() => void) | null;
}

let _measureCtx: CanvasRenderingContext2D | null = null;
const _metricCache = new Map<string, { w: number; asc: number; desc: number }>();

function measureGlyph(
  text: string,
  fontSize: number,
  italic: boolean,
  bold = false,
): { w: number; asc: number; desc: number } {
  const key = `${text}|${fontSize.toFixed(2)}|${italic ? "i" : "n"}|${bold ? "b" : "r"}`;
  const hit = _metricCache.get(key);
  if (hit) return hit;

  if (!_measureCtx && typeof document !== "undefined") {
    const c = document.createElement("canvas");
    _measureCtx = c.getContext("2d");
  }
  const weight = bold ? "600" : "400";
  const style = italic ? "italic" : "normal";
  const font = `${style} ${weight} ${fontSize}px "STIX Two Math", "KaTeX_Main", "STIX Two Text", Georgia, serif`;
  let w = text.length * fontSize * 0.54;
  let asc = fontSize * 0.76;
  let desc = fontSize * 0.24;

  if (_measureCtx) {
    _measureCtx.font = font;
    const m = _measureCtx.measureText(text);
    w = Math.max(m.width, fontSize * 0.26);
    if (m.actualBoundingBoxAscent > 0) {
      asc = Math.max(fontSize * 0.68, m.actualBoundingBoxAscent + 1);
    }
    if (m.actualBoundingBoxDescent >= 0) {
      desc = Math.max(fontSize * 0.2, m.actualBoundingBoxDescent + 1);
    }
  }
  const res = { w, asc, desc };
  _metricCache.set(key, res);
  return res;
}

const PREC_SVG: Record<string, number> = {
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

const INFIX_GLYPH: Record<string, string> = {
  Add: "+",
  Subtract: "−",
  Multiply: "·",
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

const CONST_GLYPH: Record<string, string> = {
  NaturalNumbers: "ℕ",
  Integers: "ℤ",
  Rationals: "ℚ",
  RealNumbers: "ℝ",
  Booleans: "Prop",
  True: "⊤",
  False: "⊥",
  Pi: "π",
  ExponentialE: "e",
  "MathWars.sumTo": "sumTo",
  "MathWars.sumOdds": "sumOdds",
  "MathWars.eulerPoly": "eulerPoly",
};

function isSingleItalicVar(sym: string): boolean {
  return sym.length === 1 && isAsciiAlpha(sym);
}

/**
 * Recursive TeX baseline box layout (`graspable-math.tsx` `{ w, asc, desc, draw }` idiom)
 * producing Dragology-tracked `<g id={nodeId} transform={translate(x, y)}>` layers.
 */
export function layoutMathBox(
  rawNode: MathJson,
  path: number[],
  ctx: MathLayoutCtx,
  parentPrec = 0,
): MathBox {
  const u = unwrapMathJson(rawNode);
  const nodeId = makeNodeId(ctx.cellId, path, rawNode);
  const fs = ctx.fontSize;
  const isTarget = ctx.highlightedIds.has(nodeId);
  const dragFn = ctx.getDragSpec?.(nodeId, path, rawNode);

  const head = Array.isArray(u) && u.length > 0 ? String(unwrapMathJson(u[0])) : "";
  const myPrec = head ? (PREC_SVG[head] ?? 90) : 100;
  const needParens = Array.isArray(u) && u.length > 0 && myPrec < parentPrec;

  const wrapGroup = (
    innerW: number,
    asc: number,
    desc: number,
    drawChildren: (offsetX: number) => Svgx[],
    withParens = false,
  ): MathBox => {
    const pm = withParens ? measureGlyph("(", fs, false) : null;
    const offsetX = pm ? pm.w + 2 : 0;
    const totalW = pm ? pm.w + 2 + innerW + 2 + pm.w : innerW;
    const totalAsc = pm ? Math.max(asc, pm.asc) : asc;
    const totalDesc = pm ? Math.max(desc, pm.desc) : desc;
    return {
      w: totalW,
      asc: totalAsc,
      desc: totalDesc,
      draw: (x: number, y: number) => (
        <g
          id={nodeId}
          transform={translate(x, y)}
          dragologyOnDrag={dragFn}
          dragologyZIndex={ctx.draggedId === nodeId ? "/2" : undefined}
          style={dragFn ? { cursor: "grab" } : undefined}
        >
          <rect
            dragologyKey="hit-bg"
            x={-2}
            y={-totalAsc - 1}
            width={totalW + 4}
            height={totalAsc + totalDesc + 2}
            rx={3}
            fill={isTarget ? ctx.linkWashColor : "transparent"}
            pointerEvents={dragFn || isTarget ? "all" : "none"}
          />
          {pm && (
            <text
              dragologyKey="lp"
              x={0}
              y={0}
              fontSize={fs}
              fontFamily='"STIX Two Math", serif'
              fill={ctx.mutedColor}
              pointerEvents="none"
            >
              (
            </text>
          )}
          {drawChildren(offsetX)}
          {pm && (
            <text
              dragologyKey="rp"
              x={offsetX + innerW + 2}
              y={0}
              fontSize={fs}
              fontFamily='"STIX Two Math", serif'
              fill={ctx.mutedColor}
              pointerEvents="none"
            >
              )
            </text>
          )}
        </g>
      ),
    };
  };

  if (typeof u === "number") {
    const label = u < 0 ? `−${Math.abs(u)}` : String(u);
    const m = measureGlyph(label, fs, false);
    return wrapGroup(m.w, m.asc, m.desc, (ox) => [
      <text
        dragologyKey="num"
        x={ox}
        y={0}
        fontSize={fs}
        fontFamily='"STIX Two Math", "STIX Two Text", serif'
        fill={isTarget ? ctx.linkInkColor : ctx.inkColor}
        pointerEvents="none"
      >
        {label}
      </text>,
    ]);
  }

  if (typeof u === "string") {
    const mapped = CONST_GLYPH[u] ?? u;
    const italic = !(u in CONST_GLYPH) && isSingleItalicVar(mapped);
    const m = measureGlyph(mapped, fs, italic);
    return wrapGroup(m.w, m.asc, m.desc, (ox) => [
      <text
        dragologyKey="sym"
        x={ox}
        y={0}
        fontSize={fs}
        fontStyle={italic ? "italic" : "normal"}
        fontFamily='"STIX Two Math", "STIX Two Text", serif'
        fill={isTarget ? ctx.linkInkColor : ctx.inkColor}
        pointerEvents="none"
      >
        {mapped}
      </text>,
    ]);
  }

  if (!Array.isArray(u) || u.length === 0) {
    return wrapGroup(4, fs * 0.6, fs * 0.2, () => []);
  }

  const args = u.slice(1);

  if (head === "HasType" && args.length === 2) {
    return layoutMathBox(args[0], [...path, 1], ctx, parentPrec);
  }

  if ((head === "Divide" || head === "Rational") && args.length === 2) {
    const childCtx = { ...ctx, fontSize: fs * 0.92 };
    const top = layoutMathBox(args[0], [...path, 1], childCtx, 0);
    const bot = layoutMathBox(args[1], [...path, 2], childCtx, 0);
    const overhang = fs * 0.22;
    const barW = Math.max(top.w, bot.w) + 2 * overhang;
    const barY = -fs * 0.28;
    const gap = fs * 0.18;
    const topY = barY - gap - top.desc;
    const botY = barY + gap + bot.asc;
    const asc = -topY + top.asc;
    const desc = botY + bot.desc;
    return wrapGroup(
      barW + 4,
      asc,
      desc,
      (ox) => [
        <line
          dragologyKey="bar"
          x1={ox + 2}
          y1={barY}
          x2={ox + 2 + barW}
          y2={barY}
          stroke={ctx.inkColor}
          strokeWidth={1.15}
          pointerEvents="none"
        />,
        top.draw(ox + 2 + (barW - top.w) / 2, topY),
        bot.draw(ox + 2 + (barW - bot.w) / 2, botY),
      ],
      needParens,
    );
  }

  if (head === "Power" && args.length === 2) {
    const base = layoutMathBox(args[0], [...path, 1], ctx, 80);
    const scriptCtx = { ...ctx, fontSize: fs * 0.7 };
    const exp = layoutMathBox(args[1], [...path, 2], scriptCtx, 0);
    const expY = -Math.max(fs * 0.42, base.asc - exp.desc * 0.6);
    const totalW = base.w + 1.5 + exp.w;
    const asc = Math.max(base.asc, -expY + exp.asc);
    return wrapGroup(
      totalW,
      asc,
      base.desc,
      (ox) => [base.draw(ox, 0), exp.draw(ox + base.w + 1.5, expY)],
      needParens,
    );
  }

  if (head === "Sqrt" && args.length === 1) {
    const inner = layoutMathBox(args[0], [...path, 1], ctx, 0);
    const radW = fs * 0.58;
    const padTop = fs * 0.16;
    const asc = inner.asc + padTop + 2;
    const totalW = radW + inner.w + 3;
    return wrapGroup(
      totalW,
      asc,
      inner.desc,
      (ox) => [
        <path
          dragologyKey="rad"
          d={`M ${ox} ${-asc * 0.35} L ${ox + radW * 0.38} ${inner.desc * 0.5} L ${ox + radW * 0.85} ${-asc + 1} L ${ox + totalW} ${-asc + 1}`}
          fill="none"
          stroke={ctx.inkColor}
          strokeWidth={1.15}
          pointerEvents="none"
        />,
        inner.draw(ox + radW, 0),
      ],
      needParens,
    );
  }

  if ((head === "Negate" || head === "Not") && args.length === 1) {
    const glyph = head === "Negate" ? "−" : "¬";
    const clickableRoot = path.length === 0 && head === "Not" && !!ctx.rootConnectiveAction;
    const gm = measureGlyph(glyph, fs, false);
    const inner = layoutMathBox(args[0], [...path, 1], ctx, myPrec);
    const gap = 2;
    const totalW = gm.w + gap + inner.w;
    const asc = Math.max(gm.asc, inner.asc);
    const desc = Math.max(gm.desc, inner.desc);
    return wrapGroup(
      totalW,
      asc,
      desc,
      (ox) => [
        <g
          dragologyKey="op"
          transform={translate(ox, 0)}
          onClick={
            clickableRoot
              ? (e) => {
                  e.stopPropagation();
                  ctx.rootConnectiveAction?.();
                }
              : undefined
          }
          style={clickableRoot ? { cursor: "pointer" } : undefined}
        >
          <rect
            dragologyKey="op-bg"
            x={-3}
            y={-gm.asc}
            width={gm.w + 6}
            height={gm.asc + gm.desc}
            rx={3}
            fill={clickableRoot ? ctx.linkWashColor : "transparent"}
          />
          <text
            dragologyKey="op-txt"
            x={0}
            y={0}
            fontSize={fs}
            fontFamily='"STIX Two Math", serif'
            fill={clickableRoot ? ctx.linkInkColor : ctx.inkColor}
          >
            {glyph}
          </text>
        </g>,
        inner.draw(ox + gm.w + gap, 0),
      ],
      needParens,
    );
  }

  if ((head === "ForAll" || head === "Exists") && args.length === 2) {
    const qGlyph = head === "ForAll" ? "∀" : "∃";
    const clickableRoot =
      path.length === 0 && (head === "ForAll" || head === "Exists") && !!ctx.rootConnectiveAction;
    const qm = measureGlyph(qGlyph, fs, false);
    const binder = layoutMathBox(args[0], [...path, 1], ctx, 0);
    const cm = measureGlyph(", ", fs, false);
    const body = layoutMathBox(args[1], [...path, 2], ctx, 0);
    const x1 = qm.w + 4;
    const x2 = x1 + binder.w;
    const x3 = x2 + cm.w + 3;
    const totalW = x3 + body.w;
    const asc = Math.max(qm.asc, binder.asc, body.asc);
    const desc = Math.max(qm.desc, binder.desc, body.desc);
    return wrapGroup(
      totalW,
      asc,
      desc,
      (ox) => [
        <g
          dragologyKey="q"
          transform={translate(ox, 0)}
          onClick={
            clickableRoot
              ? (e) => {
                  e.stopPropagation();
                  ctx.rootConnectiveAction?.();
                }
              : undefined
          }
          style={clickableRoot ? { cursor: "pointer" } : undefined}
        >
          <rect
            dragologyKey="q-bg"
            x={-3}
            y={-qm.asc}
            width={qm.w + 6}
            height={qm.asc + qm.desc}
            rx={3}
            fill={clickableRoot ? ctx.linkWashColor : "transparent"}
          />
          <text
            dragologyKey="q-txt"
            x={0}
            y={0}
            fontSize={fs}
            fontFamily='"STIX Two Math", serif'
            fill={clickableRoot ? ctx.linkInkColor : ctx.inkColor}
          >
            {qGlyph}
          </text>
        </g>,
        binder.draw(ox + x1, 0),
        <text
          dragologyKey="c"
          x={ox + x2}
          y={0}
          fontSize={fs}
          fontFamily='"STIX Two Text", serif'
          fill={ctx.mutedColor}
          pointerEvents="none"
        >
          ,
        </text>,
        body.draw(ox + x3, 0),
      ],
      needParens,
    );
  }

  if (head === "Tuple") {
    const kids = args.map((a, idx) => layoutMathBox(a, [...path, idx + 1], ctx, 0));
    const sep = fs * 0.45;
    let curX = 0;
    const xs = kids.map((k) => {
      const start = curX;
      curX += k.w + sep;
      return start;
    });
    const totalW = Math.max(0, curX - sep);
    const asc = Math.max(fs * 0.7, ...kids.map((k) => k.asc));
    const desc = Math.max(fs * 0.2, ...kids.map((k) => k.desc));
    return wrapGroup(totalW, asc, desc, (ox) => kids.map((k, idx) => k.draw(ox + xs[idx], 0)), needParens);
  }

  if (head in INFIX_GLYPH && args.length >= 2) {
    if (
      head === "Multiply" &&
      args.length === 2 &&
      typeof unwrapMathJson(args[0]) === "string" &&
      unwrapMathJson(args[0]) === unwrapMathJson(args[1]) &&
      isSingleItalicVar(String(unwrapMathJson(args[0])))
    ) {
      const base = layoutMathBox(args[0], [...path, 1], ctx, 80);
      const supM = measureGlyph("2", fs * 0.7, false);
      const expY = -Math.max(fs * 0.42, base.asc - supM.desc * 0.6);
      const totalW = base.w + 1.5 + supM.w;
      const asc = Math.max(base.asc, -expY + supM.asc);
      return wrapGroup(
        totalW,
        asc,
        base.desc,
        (ox) => [
          base.draw(ox, 0),
          <text
            dragologyKey="sq"
            x={ox + base.w + 1.5}
            y={expY}
            fontSize={fs * 0.7}
            fontFamily='"STIX Two Math", serif'
            fill={ctx.inkColor}
            pointerEvents="none"
          >
            2
          </text>,
        ],
        needParens,
      );
    }

    const opGlyph = INFIX_GLYPH[head];
    const useImplicitMul =
      head === "Multiply" &&
      args.every((a) => {
        const au = unwrapMathJson(a);
        return typeof au === "number" || typeof au === "string" || Array.isArray(au);
      });

    const kids = args.map((arg, idx) => {
      const childPrec =
        head === "Implies"
          ? idx === 0
            ? myPrec + 1
            : myPrec
          : head === "Subtract" && idx > 0
            ? myPrec + 1
            : myPrec;
      return layoutMathBox(arg, [...path, idx + 1], ctx, childPrec);
    });

    const opM = measureGlyph(opGlyph, fs, false);
    const pad = head === "Multiply" ? (useImplicitMul ? 1.8 : 3.5) : 5.5;
    const clickableRoot =
      path.length === 0 &&
      (head === "Implies" || head === "And" || head === "Or") &&
      !!ctx.rootConnectiveAction;

    let curX = 0;
    const childXs: number[] = [];
    const opXs: number[] = [];
    kids.forEach((k, idx) => {
      if (idx > 0) {
        const prevU = unwrapMathJson(args[idx - 1]);
        const curU = unwrapMathJson(args[idx]);
        const omitDot =
          useImplicitMul && !(typeof prevU === "number" && typeof curU === "number");
        if (omitDot) {
          opXs.push(-1);
          curX += pad;
        } else {
          curX += pad;
          opXs.push(curX);
          curX += opM.w + pad;
        }
      }
      childXs.push(curX);
      curX += k.w;
    });

    const asc = Math.max(opM.asc, ...kids.map((k) => k.asc));
    const desc = Math.max(opM.desc, ...kids.map((k) => k.desc));

    return wrapGroup(
      curX,
      asc,
      desc,
      (ox) => {
        const els: Svgx[] = [];
        kids.forEach((k, idx) => {
          if (idx > 0 && opXs[idx - 1] >= 0) {
            const opPos = ox + opXs[idx - 1];
            els.push(
              <g
                dragologyKey={`op-${idx}`}
                transform={translate(opPos, 0)}
                onClick={
                  clickableRoot
                    ? (e) => {
                        e.stopPropagation();
                        ctx.rootConnectiveAction?.();
                      }
                    : undefined
                }
                style={clickableRoot ? { cursor: "pointer" } : undefined}
              >
                <rect
                  dragologyKey="op-bg"
                  x={-3}
                  y={-opM.asc}
                  width={opM.w + 6}
                  height={opM.asc + opM.desc}
                  rx={3}
                  fill={clickableRoot ? ctx.linkWashColor : "transparent"}
                />
                <text
                  dragologyKey="op-txt"
                  x={0}
                  y={0}
                  fontSize={fs}
                  fontFamily='"STIX Two Math", serif'
                  fill={clickableRoot ? ctx.linkInkColor : ctx.inkColor}
                >
                  {opGlyph}
                </text>
              </g>,
            );
          }
          els.push(k.draw(ox + childXs[idx], 0));
        });
        return els;
      },
      needParens,
    );
  }

  const headLabel = CONST_GLYPH[head] ?? head;
  const hm = measureGlyph(headLabel, fs, false);
  const argBoxes = args.map((a, idx) => layoutMathBox(a, [...path, idx + 1], ctx, 95));
  let curX = hm.w + 4;
  const xs = argBoxes.map((ab) => {
    const sx = curX;
    curX += ab.w + 4;
    return sx;
  });
  const totalW = Math.max(hm.w, curX - 4);
  const asc = Math.max(hm.asc, ...argBoxes.map((a) => a.asc));
  const desc = Math.max(hm.desc, ...argBoxes.map((a) => a.desc));
  return wrapGroup(
    totalW,
    asc,
    desc,
    (ox) => [
      <text
        dragologyKey="fn"
        x={ox}
        y={0}
        fontSize={fs}
        fontFamily='"STIX Two Text", serif'
        fill={ctx.inkColor}
        pointerEvents="none"
      >
        {headLabel}
      </text>,
      ...argBoxes.map((ab, idx) => ab.draw(ox + xs[idx], 0)),
    ],
    needParens,
  );
}

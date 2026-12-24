import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { boundChecks, boundTime } from "./bound.js";
import { BindingTimes } from "./evaluate.js";
import { BOUND, Rat } from "./rational.js";
import { type ResultData, type ResultMap, runCase } from "./result.js";
import { printRel } from "./system.js";
import { arbCaseText } from "./testing/arbitraries.js";
import { resolvedCase } from "./testing/cases.js";

const L0 = { level: "L0", extensions: [] } as const;

/** Every rational in a result. */
function values(d: ResultData, out: Rat[] = []): Rat[] {
  if (d instanceof Rat) out.push(d);
  else if (Array.isArray(d)) for (const x of d) values(x, out);
  else if (typeof d === "object") for (const x of Object.values(d as ResultMap)) values(x, out);
  return out;
}

/** Result data as JSON, each rational as its number atom. */
function json(d: ResultData | undefined): string {
  return String(JSON.stringify(d, (_, v) => (v instanceof Rat ? v.toString() : v)));
}

/** A result's data at a path of keys, as JSON, for comparing. */
function at(r: ResultMap, ...keys: string[]): string {
  let d: ResultData | undefined = r;
  for (const k of keys)
    d = d !== undefined && typeof d === "object" && !Array.isArray(d) ? (d as ResultMap)[k] : undefined;
  return json(d);
}

describe("boundChecks", () => {
  it("lists every operator, in term-path order, with the guards it is evaluated under", () => {
    const text = `
contract:
  params: {t: {domain: int}}
  for_some: {h: {domain: int}}
  let: {s: [$pow, 2, t]}
  rules: {r: [$lt, [$mul, h, h], [$add, t, 1]]}
  requires: {q: {term: [$sub, h, 1], when: [[$gt, [$add, h, 1], 0]], domain: int}}
  accepts: {a: [h, [$mul, h, [$if, [$gt, t, 0], [$pow, 3, t], [$neg, t]]]]}
instances: {i: {t: 1}}
`;
    const system = resolvedCase(text).system;
    const times = new BindingTimes(system);
    const checks = boundChecks(system).map(
      (b) => `${b.at} ${boundTime(b, times)}${b.guards.map((g) => ` ${printRel(g)}`).join("")}`,
    );
    expect(checks).toEqual([
      "accepts.a[1] call",
      "accepts.a[1].$mul[1].$if[1] parameter [$gt, t, 0]",
      "accepts.a[1].$mul[1].$if[2] parameter [$le, t, 0]",
      "let.s parameter",
      "requires.q.term call [$gt, [$add, h, 1], 0]",
      "requires.q.when[0].$gt[0] call",
      "rules.r.$lt[0] call",
      "rules.r.$lt[1] parameter",
    ]);
  });
});

/** The text of a case whose yielded dim y[1] is `node`, with one parameter `t` and one variable `w`. */
function caseText(node: string, t: bigint, w: bigint): string {
  return `
contract:
  params: {t: {domain: int}}
  for_some: {w: {domain: int, ge: 1}}
  accepts: {x: [w]}
  yields: {y: [w, ${node}]}
instances: {i: {t: ${t}}}
invocations: {c: {instance: i, shapes: {x: [${w}]}}}
`;
}

type Stage = "constant" | "parameter" | "call";

/** A product of two bounded integers, `p` positive, and whether it is past the bound. */
const arbProduct = fc
  .tuple(fc.bigInt({ min: 2n, max: BOUND }), fc.boolean(), fc.boolean())
  .chain(([p, negative, past]) => {
    const most = BOUND / p;
    const q = past ? fc.bigInt({ min: most + 1n, max: BOUND }) : fc.bigInt({ min: 1n, max: most });
    return q.map((q) => ({ p, q: negative ? -q : q, past }));
  });

/** A power of a bounded integer `p` with a positive exponent, and whether it is past the bound. */
const arbPower = fc.tuple(fc.bigInt({ min: 2n, max: 1n << 26n }), fc.boolean()).chain(([p, past]) => {
  let most = 1n;
  while (p ** (most + 1n) <= BOUND) most++;
  const k = past ? fc.bigInt({ min: most + 1n, max: BOUND }) : fc.bigInt({ min: 1n, max: most });
  return k.map((k) => ({ p, k, past }));
});

describe("values are bounded", () => {
  it("every value a solve reports is bounded", async () => {
    let pastSeen = 0;
    await fc.assert(
      fc.property(arbCaseText, (text) => {
        const r = runCase(text, L0);
        for (const v of values(r)) expect(v.isBounded()).toBe(true);
        if (json(r).includes('"bound"')) pastSeen++;
      }),
      { numRuns: 400 },
    );
    expect(pastSeen).toBeGreaterThan(0);
  });

  it("values well inside the bound solve as exact arithmetic says", async () => {
    const small = fc.bigInt({ min: -(1n << 15n), max: 1n << 15n });
    await fc.assert(
      fc.property(small, small, fc.bigInt({ min: 1n, max: 1n << 15n }), small, (k, t, w, c) => {
        const r = runCase(caseText(`[$add, [$mul, w, t, ${k}], ${c}]`, t, w), L0);
        expect(at(r, "instances", "i", "outcome")).toBe('"instantiated"');
        const y = [w, w * t * k + c];
        const failures = y.flatMap((v, i) =>
          v >= 1n ? [] : [{ check: "membership", at: `yields.y[${i}]`, value: v.toString() }],
        );
        if (failures.length === 0) {
          expect(at(r, "invocations", "c")).toBe(
            JSON.stringify({ outcome: "accepted", witness: { w: `${w}` }, shapes: { x: [`${w}`], y: y.map(String) } }),
          );
        } else {
          expect(at(r, "invocations", "c")).toBe(JSON.stringify({ outcome: "rejected", failures }));
        }
      }),
    );
  });

  it("one value pushed past the bound gives `bound` at its node, at the stage of its binding time", async () => {
    const arbNode = fc.oneof(
      arbProduct.map(({ p, q, past }) => ({ p, past, node: (a: string) => `[$mul, ${a}, ${q}]` })),
      arbPower.map(({ p, k, past }) => ({ p, past, node: (a: string) => `[$pow, ${a}, ${k}]` })),
    );
    await fc.assert(
      fc.property(fc.constantFrom<Stage>("constant", "parameter", "call"), arbNode, (stage, { p, past, node }) => {
        const operand = stage === "constant" ? `${p}` : stage === "parameter" ? "t" : "w";
        const r = runCase(caseText(node(operand), stage === "parameter" ? p : 1n, stage === "call" ? p : 1n), L0);
        const where = "yields.y[1]";
        // Within the bound, a y[1] below 1 is outside its membership, `int_ge_1`, checked at the same stage: a
        // problem, a refusal or a failure, but not `bound`.
        if (stage === "constant") {
          if (past) expect(at(r, "problems")).toBe(JSON.stringify([{ at: where, code: "bound" }]));
          else expect(at(r, "problems")).not.toContain('"bound"');
          return;
        }
        expect(at(r, "outcome")).toBe('"valid"');
        if (stage === "parameter") {
          if (past)
            expect(at(r, "instances", "i")).toBe(JSON.stringify({ outcome: "refused", check: "bound", at: where }));
          else expect(at(r, "instances", "i")).not.toContain('"bound"');
          return;
        }
        expect(at(r, "instances", "i")).toBe(JSON.stringify({ outcome: "instantiated" }));
        const failures = at(r, "invocations", "c", "failures");
        if (past) expect(failures).toBe(JSON.stringify([{ check: "bound", at: where }]));
        else expect(failures).not.toContain('"bound"');
      }),
      { numRuns: 300 },
    );
  });
});

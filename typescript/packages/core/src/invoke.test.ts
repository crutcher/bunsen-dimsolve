import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { Evaluator } from "./evaluate.js";
import { instantiate, type ProcessInstance } from "./instantiate.js";
import { invoke } from "./invoke.js";
import { Rat } from "./rational.js";
import { compile } from "./template.js";
import { resolvedCase } from "./testing/cases.js";

function instance(text: string, params: Record<string, bigint> = {}): ProcessInstance {
  const t = compile(resolvedCase(text), { level: "L0", extensions: [] });
  const o = instantiate(t, new Map(Object.entries(params).map(([k, v]) => [k, Rat.of(v)])));
  if (o.outcome !== "instantiated") throw new Error(o.outcome);
  return o.instance;
}

function run(inst: ProcessInstance, shapes: Record<string, bigint[]>): string[] {
  const o = invoke(inst, new Map(Object.entries(shapes).map(([k, v]) => [k, v.map((x) => Rat.of(x))])));
  if (o.outcome === "accepted") {
    return [...o.solution.witness].map(([k, v]) => `${k}=${v}`);
  }
  return o.failures.map((f) => `${f.check} ${f.at}${f.value === undefined ? "" : ` ${f.value}`}`);
}

const BOUNDARY = `
contract:
  for_some:
    b: {domain: int, ge: 2}
    c: {domain: int, mod: 2}
  accepts:
    x: [b, c, (+ b 1)]
  yields:
    y: [(- b 1)]
`;

const GROUND = `
contract:
  params: {tile: {domain: int_ge_1}, scale: {domain: rat}}
  for_some: {b: {domain: int, ge: 1}, n: {domain: int, ge: 1}, w: {domain: int}}
  let:
    half: {be: (/ n 2), domain: int}
    step: (/ tile scale)
  rules: {wide: (= w (* n tile))}
  requires: {ordered: {term: (- n b), domain: int, ge: 0}}
  accepts: {x: [b, b, n]}
  yields: {y: [b, w, half, step]}
instances: {base: {tile: 4, scale: 2}}
`;

describe("invoke", () => {
  it("accepts, with the witness", () => {
    expect(run(instance(BOUNDARY), { x: [2n, 4n, 3n] })).toEqual(["b=2", "c=4"]);
  });

  it("reports the failures on the boundary, and none that read a tainted value", () => {
    expect(run(instance(BOUNDARY), { x: [1n, 3n, 5n] })).toEqual([
      "membership contract.for_some.b 1",
      "membership contract.for_some.c 3",
    ]);
    expect(run(instance(BOUNDARY), { x: [2n, 4n, 5n] })).toEqual(["equality contract.accepts.x[2] 3"]);
  });

  it("taints what reads a given dim outside the dims' membership", () => {
    const g = instance(GROUND, { tile: 4n, scale: 2n });
    expect(run(g, { x: [2n, 2n, 6n] })).toEqual(["b=2", "n=6", "w=24"]);
    expect(run(g, { x: [2n, 3n, 6n] })).toEqual(["equality contract.accepts.x[1] 2"]);
    expect(run(g, { x: [2n, 2n, 5n] })).toEqual(["membership contract.let.half 5/2"]);
    expect(run(g, { x: [2n, 2n, 0n] })).toEqual(["membership contract.accepts.x[2] 0"]);
  });

  it("reports an operator's requirement at its operand, and taints the operator's value", () => {
    const text = `
contract:
  for_some: {a: {domain: rat}, d: {domain: rat}, e: {domain: int}}
  rules: {r: (= d (- e 1))}
  accepts: {x: [a, e]}
  yields: {y: [(/ a d), (+ 1 (/ a d))]}
`;
    expect(run(instance(text), { x: [3n, 1n] })).toEqual([
      "membership contract.yields.y[0]/1 0",
      "membership contract.yields.y[1]/1/1 0",
    ]);
    expect(run(instance(text), { x: [3n, 4n] })).toEqual(["a=3", "d=3", "e=4"]);
  });

  it("agrees with forward evaluation of the witness it gives", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}}
  let: {s: (+ b c)}
  rules: {r: (= n (* s 2))}
  accepts: {x: [b, c, (- n b)]}
  yields: {y: [n, (* 3 s)]}
`;
    const inst = instance(text);
    fc.assert(
      fc.property(fc.array(fc.bigInt({ min: -3n, max: 12n }), { minLength: 3, maxLength: 3 }), (dims) => {
        const shapes = new Map([["x", dims.map((d) => Rat.of(d))]]);
        const o = invoke(inst, shapes);
        if (o.outcome !== "accepted") return;
        const w = o.solution.witness;
        const ev = new Evaluator(inst.template.system, { param: () => undefined, variable: (n) => w.get(n) });
        const sys = inst.template.system;
        sys.accepts[0]?.dims.forEach((d, i) => {
          expect(ev.term(d)?.toString()).toBe(dims[i]?.toString());
        });
        expect(sys.rules.every((r) => ev.rel(r.rel) === true)).toBe(true);
        expect(o.solution.shapes.get("y")?.map(String)).toEqual(sys.yields[0]?.dims.map((d) => String(ev.term(d))));
      }),
    );
  });

  it("fails a call-time node past the bound, with no value, and taints what reads it", () => {
    const text = `
contract:
  for_some: {w: {domain: int, ge: 1}}
  let: {sq: {be: (* w w), domain: int, le: 10}}
  accepts: {x: [w]}
  yields: {y: [(* w w), (+ sq 1), (if (> w 5) (^ 2 60) 1), (+ 1 (* (- w w) (^ (- w 2) 100)))]}
`;
    const inst = instance(text);
    expect(run(inst, { x: [3n] })).toEqual(["w=3"]);
    expect(run(inst, { x: [94906266n] })).toEqual([
      "bound contract.let.sq.be",
      "bound contract.yields.y[0]",
      "bound contract.yields.y[2]/1",
      "bound contract.yields.y[3]/1/1",
    ]);
    expect(run(inst, { x: [94906265n] })).toEqual([
      "membership contract.let.sq 9007199136250225",
      "bound contract.yields.y[2]/1",
      "bound contract.yields.y[3]/1/1",
    ]);
  });
});

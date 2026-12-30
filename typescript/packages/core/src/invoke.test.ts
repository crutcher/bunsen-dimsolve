import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { firstPath } from "./determine.js";
import { Evaluator } from "./evaluate.js";
import { instantiate, type ProcessInstance } from "./instantiate.js";
import { requirementAt, stepRequirements } from "./invert.js";
import { invoke } from "./invoke.js";
import { Membership } from "./membership.js";
import type { Profile } from "./profile.js";
import { Rat } from "./rational.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { runResolved } from "./result.js";
import { compile } from "./template.js";
import {
  arbCaseText,
  arbL1CaseText,
  arbL2CaseText,
  arbL3CaseText,
  arbL4CaseText,
  arbL5CaseText,
} from "./testing/arbitraries.js";
import { allPublic, firstValues, onlyCase, resolvedCase } from "./testing/cases.js";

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
    x: [b, c, [$add, b, 1]]
  yields:
    y: [[$sub, b, 1]]
`;

const GROUND = `
contract:
  params: {tile: {domain: int_ge_1}, scale: {domain: rat}}
  for_some: {b: {domain: int, ge: 1}, n: {domain: int, ge: 1}, w: {domain: int}}
  let:
    half: {be: [$ratio, n, 2], domain: int}
    step: [$ratio, tile, scale]
  rules: {wide: [$eq, w, [$mul, n, tile]]}
  requires: {ordered: {term: [$sub, n, b], domain: int, ge: 0}}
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
      "membership for_some.b 1",
      "membership for_some.c 3",
    ]);
    expect(run(instance(BOUNDARY), { x: [2n, 4n, 5n] })).toEqual(["equality accepts.x[2] 3"]);
  });

  it("taints what reads a given dim outside the dims' membership", () => {
    const g = instance(GROUND, { tile: 4n, scale: 2n });
    expect(run(g, { x: [2n, 2n, 6n] })).toEqual(["b=2", "n=6", "w=24"]);
    expect(run(g, { x: [2n, 3n, 6n] })).toEqual(["equality accepts.x[1] 2"]);
    expect(run(g, { x: [2n, 2n, 5n] })).toEqual(["membership let.half 5/2"]);
    expect(run(g, { x: [2n, 2n, 0n] })).toEqual(["membership accepts.x[2] 0"]);
  });

  it("reports an operator's requirement at its operand, and taints the operator's value", () => {
    const text = `
contract:
  for_some: {a: {domain: rat}, d: {domain: rat}, e: {domain: int}}
  rules: {r: [$eq, d, [$sub, e, 1]]}
  accepts: {x: [a, e]}
  yields: {y: [[$ratio, a, d], [$add, 1, [$ratio, a, d]]]}
`;
    expect(run(instance(text), { x: [3n, 1n] })).toEqual([
      "membership yields.y[0].$ratio[1] 0",
      "membership yields.y[1].$add[1].$ratio[1] 0",
    ]);
    expect(run(instance(text), { x: [3n, 4n] })).toEqual(["a=3", "d=3", "e=4"]);
  });

  it("agrees with forward evaluation of the witness it gives", async () => {
    const text = `
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}}
  let: {s: [$add, b, c]}
  rules: {r: [$eq, n, [$mul, s, 2]]}
  accepts: {x: [b, c, [$sub, n, b]]}
  yields: {y: [n, [$mul, 3, s]]}
`;
    const inst = instance(text);
    await fc.assert(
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
  let: {sq: {be: [$mul, w, w], domain: int, le: 10}}
  accepts: {x: [w]}
  yields: {y: [[$mul, w, w], [$add, sq, 1], [$if, [$gt, w, 5], [$pow, 2, 60], 1], [$add, 1, [$mul, [$sub, w, w], [$pow, [$sub, w, 2], 100]]]]}
`;
    const inst = instance(text);
    expect(run(inst, { x: [3n] })).toEqual(["w=3"]);
    expect(run(inst, { x: [94906266n] })).toEqual([
      "bound let.sq.be",
      "bound yields.y[0]",
      "bound yields.y[2].$if[1]",
      "bound yields.y[3].$add[1].$mul[1]",
    ]);
    expect(run(inst, { x: [94906265n] })).toEqual([
      "membership let.sq 9007199136250225",
      "bound yields.y[2].$if[1]",
      "bound yields.y[3].$add[1].$mul[1]",
    ]);
  });
});

const L1: Profile = { level: "L1", extensions: [] };

function instance1(text: string, params: Record<string, bigint> = {}): ProcessInstance {
  const t = compile(resolvedCase(text), L1);
  const o = instantiate(t, new Map(Object.entries(params).map(([k, v]) => [k, Rat.of(v)])));
  if (o.outcome !== "instantiated") throw new Error(o.outcome);
  return o.instance;
}

describe("invoke at L1", () => {
  it("solves each variable by inversion, through every operator L1 inverts", () => {
    const text = `
contract:
  params: {t: {domain: int, ge: 1}}
  for_some: {b: {domain: int}, h: {domain: rat}, w: {domain: rat, witness: public}, q: {domain: rat, witness: public}}
  let: {s: [$neg, [$sub, w, b]]}
  rules: {ratio: [$eq, [$ratio, 6, q], b]}
  accepts: {x: [b, [$add, [$mul, h, t], 2], s]}
instances: {i: {t: 4}}
`;
    // h = (14 - 2) / 4, w = b - (-5), q = 6 / 3.
    expect(run(instance1(text, { t: 4n }), { x: [3n, 14n, 5n] })).toEqual(["b=3", "h=3", "w=-2", "q=2"]);
  });

  it("fails a nonzero over a call-time value as membership at the operand, and taints the unknown", () => {
    // levels/l1/inversion/: s from [$mul, s, d], with d = 0.
    const text = `
contract:
  for_some: {d: {domain: int, ge: 0}, s: {domain: rat}}
  accepts: {a: [[$add, d, 1]], p: [[$mul, s, d]]}
  yields: {y: [[$mul, s, 2]]}
`;
    expect(run(instance1(text), { a: [1n], p: [5n] })).toEqual(["membership accepts.p[0].$mul[1] 0"]);
    expect(run(instance1(text), { a: [3n], p: [5n] })).toEqual(["d=2", "s=5/2"]);
  });

  it("fails a divisor of 0 with the unknown in the numerator: the operator's own requirement", () => {
    const text = `
contract:
  for_some: {d: {domain: rat}, h: {domain: rat}}
  rules: {r: [$eq, d, [$sub, [$ratio, h, d], 1]]}
  accepts: {a: [[$add, d, 1], [$add, [$ratio, h, d], 1]]}
`;
    // The rule, a check, evaluates [$ratio, h, d] forward: d's requirement reads d alone, clean, so it is reported there too.
    expect(run(instance1(text), { a: [1n, 3n] })).toEqual([
      "membership accepts.a[1].$add[0].$ratio[1] 0",
      "membership rules.r.$eq[1].$sub[0].$ratio[1] 0",
    ]);
  });

  it("fails the value a quotient must take when it is 0 at the call, at the quotient", () => {
    const text = `
contract:
  for_some: {w: {domain: rat}, q: {domain: rat}, n: {domain: rat}}
  rules: {ratio: [$eq, [$ratio, n, q], [$sub, w, 1]]}
  accepts: {a: [w, [$add, n, 1]]}
  yields: {y: [[$add, q, 1]]}
`;
    expect(run(instance1(text), { a: [1n, 7n] })).toEqual(["membership rules.ratio.$eq[0] 0"]);
    expect(run(instance1(text), { a: [4n, 7n] })).toEqual(["w=4", "q=2", "n=6"]);
    // A numerator of 0 fails at the numerator; with the quotient's 0, at the same step, each is reported.
    expect(run(instance1(text), { a: [4n, 1n] })).toEqual(["membership rules.ratio.$eq[0].$ratio[0] 0"]);
    expect(run(instance1(text), { a: [1n, 1n] })).toEqual([
      "membership rules.ratio.$eq[0] 0",
      "membership rules.ratio.$eq[0].$ratio[0] 0",
    ]);
  });

  it("fails a value past the bound on the way down at its node, or at the variable", () => {
    const text = `
contract:
  for_some: {h: {domain: rat}, w: {domain: rat}}
  let: {s: [$mul, h, 3]}
  accepts: {a: [[$sub, s, 9007199254740991], [$ratio, w, 3]]}
`;
    expect(run(instance1(text), { a: [9007199254740991n, 9007199254740991n] })).toEqual([
      "bound for_some.w",
      "bound let.s",
    ]);
  });

  it("fails a partial result past the bound on the way down at its operator, and the unknown has no value", () => {
    // conformance/levels/l1/partial_inversion/: a[1]'s partial h + w is 5 + w; b[1]'s partial (-v) + g is 5 - v.
    const text = `
contract:
  for_some: {h: {domain: int}, g: {domain: int}, w: {domain: int}, v: {domain: int}}
  rules: {seen: [$ne, h, 5]}
  accepts: {a: [w, [$add, h, w, [$sub, 0, w]]], b: [v, [$add, [$sub, 0, v], g, v]]}
`;
    const big = 9007199254740991n;
    expect(run(instance1(text), { a: [big, 5n], b: [big, 5n] })).toEqual(["bound accepts.a[1]"]);
    expect(run(instance1(text), { a: [1n, 4n], b: [big, 5n] })).toEqual(["h=4", "g=5", "w=1", "v=9007199254740991"]);
  });

  it("agrees with forward evaluation of the witness it gives, for any contract L1 solves", async () => {
    await fc.assert(
      fc.property(arbL1CaseText, (text) => {
        const read = readCase(text);
        const resolved = read.ok ? resolveCase(read.tree) : undefined;
        fc.pre(resolved?.ok === true);
        const r = allPublic(resolved.resolved);
        const t = compile(r, L1);
        fc.pre(t.determination.outcome === "solvable");
        const params = firstValues(r);
        const o = instantiate(t, params);
        fc.pre(o.outcome === "instantiated");
        for (const inv of r.invocations) {
          const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
          const out = invoke(o.instance, shapes);
          if (out.outcome !== "accepted") continue;
          const w = out.solution.witness;
          const ev = new Evaluator(r.system, { param: (n) => params.get(n), variable: (n) => w.get(n) });
          for (const shape of r.system.accepts) {
            shape.dims.forEach((d, i) => {
              expect(ev.term(d)?.toString()).toBe(shapes.get(shape.name)?.[i]?.toString());
            });
          }
          expect(r.system.rules.every((rule) => ev.rel(rule.rel) === true)).toBe(true);
          for (const shape of r.system.yields) {
            expect(out.solution.shapes.get(shape.name)?.map(String)).toEqual(shape.dims.map((d) => String(ev.term(d))));
          }
        }
      }),
      { numRuns: 300, seed: 17 },
    );
  });
});

const L2: Profile = { level: "L2", extensions: [] };

function instance2(text: string, params: Record<string, bigint> = {}): ProcessInstance {
  const t = compile(resolvedCase(text), L2);
  const o = instantiate(t, new Map(Object.entries(params).map(([k, v]) => [k, Rat.of(v)])));
  if (o.outcome !== "instantiated") throw new Error(JSON.stringify(o));
  return o.instance;
}

/** Resolves a case's text, or gives `undefined` when it is invalid. */
function tryResolve(text: string) {
  const read = readCase(text);
  const resolved = read.ok ? resolveCase(read.tree) : undefined;
  return resolved?.ok === true ? resolved.resolved : undefined;
}

/** A case's text resolved with every variable public, so that its witness can be evaluated forward. */
function tryResolvePublic(text: string) {
  const r = tryResolve(text);
  return r === undefined ? undefined : allPublic(r);
}

describe("invoke at L2", () => {
  const BLOCKS = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}, s: {domain: rat}, t: {domain: rat}}
  accepts: {a: [n, [$add, h, [$mul, 2, w]], [$sub, h, w]], p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, t]]}
`;

  it("solves each block by exact elimination, and checks its variables' memberships", () => {
    expect(run(instance2(BLOCKS), { a: [1n, 6n, 3n], p: [4n, 3n] })).toEqual(["h=4", "w=1", "n=1", "s=8/3", "t=-1/3"]);
    expect(run(instance2(BLOCKS), { a: [1n, 7n, 3n], p: [4n, 3n] })).toEqual([
      "membership for_some.h 13/3",
      "membership for_some.w 4/3",
    ]);
  });

  it("fails a block singular at the call as determinacy at its first equation, with no value, and taints its variables", () => {
    const text = `${BLOCKS}  yields: {y: [[$add, s, 1]]}\n`;
    expect(run(instance2(text), { a: [4n, 6n, 3n], p: [4n, 3n] })).toEqual(["determinacy accepts.p[0]"]);
    // A tainted value the block reads: its own failure alone, not the block's.
    expect(run(instance2(text), { a: [4n, 6n, 3n], p: [0n, 3n] })).toEqual(["membership accepts.p[0] 0"]);
  });

  it("fails a divisor of 0 in a coefficient at the divisor, once, and taints the block's variables", () => {
    // conformance/levels/l2/repeated_unknown.
    const text = `contract: {for_some: {d: {domain: rat}, t: {domain: rat}}, accepts: {a: [[$add, d, 1], [$add, t, [$ratio, t, d]]]}, yields: {y: [[$mul, 3, t]]}}`;
    expect(run(instance2(text), { a: [1n, 4n] })).toEqual(["membership accepts.a[1].$add[1].$ratio[1] 0"]);
    expect(run(instance2(text), { a: [3n, 4n] })).toEqual(["d=2", "t=8/3"]);
  });

  it("fails a variable past the bound at its entry, and a node of a block's equation past it at the node", () => {
    const big = 9007199254740991n;
    const vars = `contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$sub, [$mul, 3, h], [$mul, 2, w]], [$sub, [$mul, 2, h], w]]}}`;
    expect(run(instance2(vars), { a: [1n, big] })).toEqual(["bound for_some.h", "bound for_some.w"]);
    const node = `contract: {for_some: {h: {domain: int}}, accepts: {a: [[$sub, [$mul, 3, h], [$mul, 2, h]]]}}`;
    expect(run(instance2(node), { a: [big] })).toEqual(["bound accepts.a[0].$sub[0]", "bound accepts.a[0].$sub[1]"]);
    expect(run(instance2(node), { a: [5n] })).toEqual(["h=5"]);
  });

  it("agrees with forward evaluation of the witness it gives, for any contract L2 solves", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbL2CaseText, arbL1CaseText), (text) => {
        const r = tryResolvePublic(text);
        fc.pre(r !== undefined);
        const t = compile(r, L2);
        fc.pre(t.determination.outcome === "solvable");
        const params = firstValues(r);
        const o = instantiate(t, params);
        fc.pre(o.outcome === "instantiated");
        for (const inv of r.invocations) {
          const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
          const out = invoke(o.instance, shapes);
          if (out.outcome !== "accepted") continue;
          const w = out.solution.witness;
          const ev = new Evaluator(r.system, { param: (n) => params.get(n), variable: (n) => w.get(n) });
          for (const shape of r.system.accepts) {
            shape.dims.forEach((d, i) => {
              expect(ev.term(d)?.toString()).toBe(shapes.get(shape.name)?.[i]?.toString());
            });
          }
          expect(r.system.rules.every((rule) => ev.rel(rule.rel) === true)).toBe(true);
          for (const shape of r.system.yields) {
            expect(out.solution.shapes.get(shape.name)?.map(String)).toEqual(shape.dims.map((d) => String(ev.term(d))));
          }
        }
      }),
      { numRuns: 300 },
    );
  });

  it("gives back a witness chosen first, from the shapes it gives, unless a block or an inversion fails of it", async () => {
    const value = fc.oneof(
      { arbitrary: fc.integer({ min: 1, max: 6 }).map((x) => Rat.of(BigInt(x))), weight: 4 },
      { arbitrary: fc.constantFrom(Rat.of(1n, 2n), Rat.of(3n, 2n), Rat.of(-1n), Rat.ZERO), weight: 1 },
    );
    await fc.assert(
      fc.property(
        fc.oneof(arbL2CaseText, arbL1CaseText),
        fc.array(value, { minLength: 4, maxLength: 4 }),
        (text, values) => {
          const r = tryResolvePublic(text);
          fc.pre(r !== undefined);
          const t = compile(r, L2);
          const d = t.determination;
          fc.pre(d.outcome === "solvable");
          const params = firstValues(r);
          const o = instantiate(t, params);
          fc.pre(o.outcome === "instantiated");

          // The chosen witness is a solution: it meets every membership, and every node it gives a value takes one,
          // within the bound, that meets its requirements, so that every check holds of it.
          const s = r.system;
          const chosen = new Map(s.variables.map((v, i) => [v.name, values[i] as Rat]));
          fc.pre(s.variables.every((v) => v.membership.contains(chosen.get(v.name) as Rat)));
          const ev = new Evaluator(s, { param: (n) => params.get(n), variable: (n) => chosen.get(n) });
          const dimOk = (x: Rat | undefined) => x !== undefined && Membership.INT_GE_1.contains(x);
          const shapes = new Map(s.accepts.map((a) => [a.name, a.dims.map((dim) => ev.term(dim))]));
          fc.pre([...shapes.values()].every((dims) => dims.every(dimOk)));
          fc.pre(s.yields.every((y) => y.dims.every((dim) => dimOk(ev.term(dim)))));
          fc.pre(s.syms.every((x) => ev.sym(x.name) !== undefined));
          fc.pre(s.rules.every((rule) => ev.rel(rule.rel) === true));
          fc.pre(
            [...s.implied, ...s.call].every((q) => {
              if (!q.guards.every((g) => ev.rel(g) === true)) return true;
              const v = ev.term(q.operand);
              return v !== undefined && q.membership.contains(v);
            }),
          );

          const out = invoke(o.instance, shapes as Map<string, Rat[]>);
          if (out.outcome === "accepted") {
            for (const v of s.variables)
              expect(out.solution.witness.get(v.name)?.toString()).toBe(chosen.get(v.name)?.toString());
            return;
          }
          // The rightful rejections: a block singular of the chosen witness, at the call, or an inversion's requirement
          // checked at the call failing of it, at its operand or its quotient.
          const rightful = new Set([
            ...onlyCase(d.reference)
              .blocks.filter((k) => k.time === "call")
              .map((k) => `determinacy ${firstPath(k)}`),
            ...onlyCase(d.reference).bindings.flatMap((b) =>
              b.way.steps.flatMap((step) => stepRequirements(step).map((q) => `membership ${requirementAt(step, q)}`)),
            ),
          ]);
          for (const f of out.failures) expect(rightful.has(`${f.check} ${f.at}`), `${f.check} ${f.at}`).toBe(true);
        },
      ),
      { numRuns: 300 },
    );
  });

  it("gives every contract L1 solves the same outcomes as L1", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText, arbL2CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        fc.pre(compile(r, L1).determination.outcome === "solvable");
        const { profile: _a, ...l1 } = runResolved(r, L1);
        const { profile: _b, ...l2 } = runResolved(r, L2);
        expect(l2).toEqual(l1);
      }),
      { numRuns: 300 },
    );
  });
});

const L3: Profile = { level: "L3", extensions: [] };

function instance3(text: string, params: Record<string, bigint> = {}): ProcessInstance {
  const t = compile(resolvedCase(text), L3);
  const o = instantiate(t, new Map(Object.entries(params).map(([k, v]) => [k, Rat.of(v)])));
  if (o.outcome !== "instantiated") throw new Error(JSON.stringify(o));
  return o.instance;
}

describe("invoke at L3", () => {
  it("solves a variable from a division's quotient and remainder, by its defining equation", () => {
    const text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 32], [$mod, h, 32]]}}";
    expect(run(instance3(text), { a: [3n, 5n] })).toEqual(["h=101"]);
  });

  it("checks a quotient bound by an equation against its range, at the first term that writes it", () => {
    // conformance/levels/l3/division_ranges/: half binds the quotient of [$div, h, 4] as r, from a: [$mul, 2, r].
    const text = `
contract:
  for_some: {h: {domain: int}, r: {domain: rat}}
  rules: {half: [$eq, [$div, h, 4], r]}
  accepts: {a: [[$mul, 2, r], [$mod, h, 4]]}
`;
    expect(run(instance3(text), { a: [6n, 1n] })).toEqual(["h=13", "r=3"]);
    expect(run(instance3(text), { a: [5n, 1n] })).toEqual(["membership rules.half.$eq[0] 5/2"]);
    // A remainder out of [0, c): the dim gives it, and it is a membership failure at the mod.
    expect(run(instance3(text), { a: [6n, 4n] })).toEqual(["membership accepts.a[1] 4"]);
  });

  it("checks a $ceil's quotient with the $ceil's own value, the quotient negated", () => {
    const text = `contract: {for_some: {g: {domain: rat}}, accepts: {c: [[$ceil, [$ratio, g, 2]], [$add, [$mod, [$neg, [$ratio, g, 2]], 1], 1]]}}`;
    expect(run(instance3(text), { c: [3n, 1n] })).toEqual(["g=6"]);
    // m = 1 is out of [0, 1): the failure is at the mod, with its value.
    expect(run(instance3(text), { c: [3n, 2n] })).toEqual(["membership accepts.c[1].$add[0] 1"]);
    // A quotient bound in a block, not an integer: at the $ceil, with the $ceil's value, -q.
    const block = `contract: {for_some: {g: {domain: rat}}, accepts: {c: [[$add, [$ceil, g], g], [$add, [$mod, [$neg, g], 1], 1]]}}`;
    expect(run(instance3(block), { c: [5n, 1n] })).toEqual(["membership accepts.c[0].$add[0] 5/2"]);
  });

  it("checks a defining equation that defines nothing, with the value of its dividend", () => {
    // Two divisions of h: a's defining equation binds h, first in path order, and b's is a check.
    const text = `contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4], [$add, [$mod, h, 4], 1]], b: [[$div, h, 3], [$add, [$mod, h, 3], 1]]}}`;
    expect(run(instance3(text), { a: [2n, 2n], b: [3n, 1n] })).toEqual(["h=9"]);
    expect(run(instance3(text), { a: [2n, 2n], b: [2n, 1n] })).toEqual(["equality accepts.b[0].$div[0] 9"]);
    // A dividend bound first binds its division with it: a dim that disagrees is the failure.
    const forward =
      "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, [$add, [$div, h, 4], 1], [$add, [$mod, h, 4], 1]]}}";
    expect(run(instance3(forward), { a: [9n, 3n, 1n] })).toEqual(["equality accepts.a[2] 2"]);
  });

  it("fails a quotient or a remainder computed forward past the bound at its division, and leaves the other clean", () => {
    const text = `contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}, yields: {y: [[$add, [$mod, [$ratio, [$sub, 0, h], 3], 3002399751580336], 1]]}}`;
    expect(run(instance3(text), { a: [16n] })).toEqual(["bound yields.y[0].$add[0]"]);
    expect(run(instance3(text), { a: [3n] })).toEqual(["h=3"]);
    const quotient = `contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}, yields: {y: [[$add, [$mod, [$mul, h, 9007199254740991], 1/2], 1]]}}`;
    expect(run(instance3(quotient), { a: [1n] })).toEqual(["bound yields.y[0].$add[0]"]);
    // The remainder doesn't read the quotient: it keeps its value, 0, and the dim that gives 1 fails.
    const both = "contract: {for_some: {h: {domain: int}}, accepts: {x: [h, [$mod, h, 1/1000], [$div, h, 1/1000]]}}";
    expect(run(instance3(both), { x: [10000000000000n, 1n, 1n] })).toEqual([
      "bound accepts.x[1]",
      "equality accepts.x[1] 0",
    ]);
  });

  it("agrees with forward evaluation of the witness it gives, for any contract L3 solves", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbL3CaseText, arbL2CaseText), (text) => {
        const r = tryResolvePublic(text);
        fc.pre(r !== undefined);
        const t = compile(r, L3);
        fc.pre(t.determination.outcome === "solvable");
        const params = firstValues(r);
        const o = instantiate(t, params);
        fc.pre(o.outcome === "instantiated");
        for (const inv of r.invocations) {
          const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
          const out = invoke(o.instance, shapes);
          if (out.outcome !== "accepted") continue;
          const w = out.solution.witness;
          expect([...w.keys()]).toEqual(r.system.variables.map((v) => v.name));
          const ev = new Evaluator(r.system, { param: (n) => params.get(n), variable: (n) => w.get(n) });
          for (const v of r.system.variables) expect(v.membership.contains(w.get(v.name) as Rat)).toBe(true);
          for (const shape of r.system.accepts) {
            shape.dims.forEach((d, i) => {
              expect(ev.term(d)?.toString()).toBe(shapes.get(shape.name)?.[i]?.toString());
            });
          }
          expect(r.system.rules.every((rule) => ev.rel(rule.rel) === true)).toBe(true);
          for (const shape of r.system.yields) {
            expect(out.solution.shapes.get(shape.name)?.map(String)).toEqual(shape.dims.map((d) => String(ev.term(d))));
          }
        }
      }),
      { numRuns: 300 },
    );
  });

  it("accepts the shapes a witness chosen first gives, and gives it back where L3 determines it", async () => {
    // Every contract the generator gives is determined, or a stride family, so a solvable one gives back the witness.
    await fc.assert(
      fc.property(
        arbL3CaseText,
        fc.array(fc.integer({ min: -3, max: 12 }), { minLength: 3, maxLength: 3 }),
        (text, xs) => {
          const r = tryResolvePublic(text);
          fc.pre(r !== undefined);
          const t = compile(r, L3);
          fc.pre(t.determination.outcome === "solvable");
          const params = firstValues(r);
          const o = instantiate(t, params);
          fc.pre(o.outcome === "instantiated");
          const s = r.system;
          const chosen = new Map(s.variables.map((v, i) => [v.name, Rat.of(BigInt(xs[i] as number))]));
          const ev = new Evaluator(s, { param: (n) => params.get(n), variable: (n) => chosen.get(n) });
          const dimOk = (x: Rat | undefined) => x !== undefined && Membership.INT_GE_1.contains(x);
          const shapes = new Map(s.accepts.map((a) => [a.name, a.dims.map((dim) => ev.term(dim))]));
          fc.pre([...shapes.values()].every((dims) => dims.every(dimOk)));
          fc.pre(s.yields.every((y) => y.dims.every((dim) => dimOk(ev.term(dim)))));
          fc.pre(s.rules.every((rule) => ev.rel(rule.rel) === true));
          fc.pre(
            [...s.implied, ...s.call].every((q) => {
              if (!q.guards.every((g) => ev.rel(g) === true)) return true;
              const v = ev.term(q.operand);
              return v !== undefined && q.membership.contains(v);
            }),
          );
          const out = invoke(o.instance, shapes as Map<string, Rat[]>);
          expect(out.outcome).toBe("accepted");
          if (out.outcome !== "accepted") return;
          for (const v of s.variables) {
            expect(out.solution.witness.get(v.name)?.toString()).toBe(chosen.get(v.name)?.toString());
          }
        },
      ),
      { numRuns: 300 },
    );
  });

  it("gives every contract L2 solves the same outcomes as L2", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText, arbL2CaseText, arbL3CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        fc.pre(compile(r, L2).determination.outcome === "solvable");
        const { profile: _a, ...l2 } = runResolved(r, L2);
        const { profile: _b, ...l3 } = runResolved(r, L3);
        expect(l3).toEqual(l2);
      }),
      { numRuns: 300 },
    );
  });

  it("gives the outcomes and shapes it gives with every variable public, and a witness of the public ones alone", async () => {
    const show = (m: ReadonlyMap<string, Rat | readonly Rat[]>) => [...m].map(([k, v]) => `${k}=${v}`);
    await fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText, arbL2CaseText, arbL3CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const tp = compile(allPublic(r), L3);
        fc.pre(tp.determination.outcome === "solvable");
        // The rounds bind every variable alike, so none is left unbound to need `latent`.
        const t = compile(r, L3);
        expect(t.determination.outcome).toBe("solvable");
        const isPublic = new Set(r.system.variables.filter((v) => v.witness === "public").map((v) => v.name));
        const params = firstValues(r);
        const op = instantiate(tp, params);
        const o = instantiate(t, params);
        expect(o.outcome).toBe(op.outcome);
        if (o.outcome === "unsolvable" && op.outcome === "unsolvable") {
          expect(o.free).toEqual(op.free.filter((v) => isPublic.has(v)));
        }
        if (o.outcome !== "instantiated" || op.outcome !== "instantiated") return;
        for (const inv of r.invocations) {
          const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
          const outp = invoke(op.instance, shapes);
          const out = invoke(o.instance, shapes);
          if (out.outcome === "accepted" && outp.outcome === "accepted") {
            const witness = new Map([...outp.solution.witness].filter(([k]) => isPublic.has(k)));
            expect(show(out.solution.witness)).toEqual(show(witness));
            expect(show(out.solution.shapes)).toEqual(show(outp.solution.shapes));
          } else {
            expect(out).toEqual(outp);
          }
        }
      }),
      { numRuns: 300 },
    );
  });
});

const L4: Profile = { level: "L4", extensions: [] };

function instance4(text: string, params: Record<string, bigint> = {}): ProcessInstance {
  const t = compile(resolvedCase(text), L4);
  const o = instantiate(t, new Map(Object.entries(params).map(([k, v]) => [k, Rat.of(v)])));
  if (o.outcome !== "instantiated") throw new Error(JSON.stringify(o));
  return o.instance;
}

/** A call's outcome as text, as {@link run} gives it, with what a `cases` failure fixes. */
function run4(inst: ProcessInstance, shapes: Record<string, bigint[]>): string[] {
  const o = invoke(inst, new Map(Object.entries(shapes).map(([k, v]) => [k, v.map((x) => Rat.of(x))])));
  if (o.outcome === "accepted" || o.cases === undefined) return run(inst, shapes);
  const forced = [...o.cases.forced].map(([k, v]) => `${k}=${v}`).join(" ");
  return [...run(inst, shapes), `forced ${forced}`, `inadmissible ${o.cases.inadmissible.join(" ")}`];
}

/** conformance/levels/l4/undecided_case/'s contract: a split, then `h` two ways, by a power (L5) and by a product. */
const UNDECIDED = `contract: {for_some: {c: {domain: int}, h: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$add, c, 2]], [$pow, h, c], [$sub, [$mul, h, [$add, c, 4]], [$mul, 3, c]]]}}`;

const ABS = (w: string) => `contract: {for_some: {w: ${w}}, accepts: {x: [[$abs, [$sub, w, 4]]]}, yields: {y: [w]}}`;

describe("invoke at L4", () => {
  it("runs every case: accepts the one that holds, and rejects where several hold or none does (spec/levels.md, L4)", () => {
    const inst = instance4(ABS("{domain: int, ge: 1}"));
    // w = 9 holds, and w = -1 fails w's membership.
    expect(run4(inst, { x: [5n] })).toEqual(["w=9"]);
    // w = 7 and w = 1 both hold: determinacy where the two cases part.
    expect(run4(inst, { x: [3n] })).toEqual(["determinacy accepts.x[0]"]);
    // w = 7 and w = 1 fail w's membership with different values: no failure is shared.
    expect(run4(instance4(ABS("{domain: int, ge: 10}")), { x: [3n] })).toEqual([
      "cases accepts.x[0]",
      "forced ",
      "inadmissible w",
    ]);
  });

  it("reports what every taken case reports, and leaves a case whose guard is false untaken, tainted or not", () => {
    // conformance/levels/l4/abs_split/: x₀ = 0 fails the dims' membership; the second case's guard, [$lt, 0, 0], is false.
    const inst = instance4(ABS("{domain: int, ge: 1, le: 6}"));
    expect(run4(inst, { x: [0n] })).toEqual(["membership accepts.x[0] 0"]);
    // w = 9 and w = -1 both fail: nothing is forced, and w has a clean value in no case.
    expect(run4(inst, { x: [5n] })).toEqual(["cases accepts.x[0]", "forced ", "inadmissible w"]);
  });

  it("reports a false guard as rule at its piecewise term, once, when no case is taken", () => {
    // conformance/levels/l4/abs_in_rule/: k = -2, so n = -2 where [$ge, n, 0], and n = 2 where [$lt, n, 0].
    const text = `contract: {for_some: {k: {domain: int}, n: {domain: int}}, rules: {r: [$eq, k, [$abs, n]]}, accepts: {x: [[$add, k, 5]]}}`;
    const inst = instance4(text);
    expect(run4(inst, { x: [3n] })).toEqual(["rule rules.r.$eq[1]"]);
    expect(run4(inst, { x: [7n] })).toEqual(["determinacy rules.r.$eq[1]"]);
    // n = 0 in the first case alone: the second's guard, [$lt, 0, 0], is false.
    expect(run4(inst, { x: [5n] })).toEqual(["k=0"]);
  });

  it("forces each public variable with one clean value in the taken cases, and taints nothing by a rule", () => {
    // conformance/levels/l4/piecewise's too_wide: w = 21 fails narrow, a rule, and w = -13 its membership.
    const text = `
contract:
  for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}
  rules: {narrow: [$lt, w, [$mul, 4, h]]}
  accepts: {x: [[$add, h, 2], [$abs, [$sub, w, 4]]]}
`;
    expect(run4(instance4(text), { x: [7n, 17n] })).toEqual(["cases accepts.x[1]", "forced h=5 w=21", "inadmissible "]);
    expect(run4(instance4(text), { x: [7n, 5n] })).toEqual(["h=5", "w=9"]);
  });

  it("parts the cases at the first split where their pieces differ", () => {
    const text = `contract: {for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}, accepts: {a: [[$abs, [$sub, h, 4]], [$abs, [$sub, w, 4]]]}}`;
    const inst = instance4(text);
    // h = 8 alone; w = 6 or 2: the cases that hold part at a[1].
    expect(run4(inst, { a: [4n, 2n] })).toEqual(["determinacy accepts.a[1]"]);
    // h = 6 or 2, and w = 9 alone: they part at a[0].
    expect(run4(inst, { a: [2n, 5n] })).toEqual(["determinacy accepts.a[0]"]);
    // conformance/levels/l4/two_abs/.
    expect(run4(inst, { a: [4n, 5n] })).toEqual(["h=8", "w=9"]);
  });

  it("drops each case whose guard over parameters is false, and runs only the cases left", () => {
    // conformance/levels/l4/parameter_guard/.
    const text = `
contract:
  params: {pad: {domain: int, ge: 0}, s: {domain: int}}
  for_some: {h: {domain: int, ge: 1}}
  accepts: {x: [[$if, [$gt, pad, 0], [$add, h, pad], [$mul, s, h]]]}
instances: {i: {pad: 0, s: 1}}
`;
    const padded = instance4(text, { pad: 2n, s: 0n });
    expect(padded.cases.map((c) => c.guards.map((g) => g.term))).toEqual([["accepts.x[0]"]]);
    expect(run4(padded, { x: [5n] })).toEqual(["h=3"]);
    expect(run4(instance4(text, { pad: 0n, s: 3n }), { x: [7n] })).toEqual(["membership for_some.h 7/3"]);
  });

  it("accepts a case that holds only when every other is refuted, and rejects where another is undecided", () => {
    // conformance/levels/l4/undecided_case/: at L4, h is inverted from x₂ through the factor c + 4, and at L5 from the
    // power.
    for (const inst of [instance4(UNDECIDED), instance5(UNDECIDED)]) {
      // c = 0 or c = -4: at L4 the factor is 0 where c = -4, and at L5 the exponent where c = 0. Both are solutions.
      expect(run4(inst, { x: [2n, 1n, 12n] })).toEqual(["determinacy accepts.x[0]"]);
      // c = 1 or c = -5: the second is refuted, by x₁ at L4, and by inverse at L5.
      expect(run4(inst, { x: [3n, 2n, 7n] })).toEqual(["c=1", "h=2"]);
    }
  });

  it("refutes a case by an operator's own requirement, and leaves it undecided by one an inversion adds", () => {
    const own = `contract: {for_some: {c: {domain: int}, h: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$sub, c, 2]], [$ratio, h, [$sub, c, 1]], [$mul, h, [$sub, c, 1]]]}}`;
    // c = 3 or c = 1: where c = 1, h's divisor c - 1 is 0, the $ratio's own requirement, which refutes.
    expect(run4(instance4(own), { x: [1n, 2n, 8n] })).toEqual(["c=3", "h=4"]);
    const factor = `contract: {for_some: {c: {domain: int}, h: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$sub, c, 2]], [$mul, h, [$sub, c, 1]], [$add, h, c]]}}`;
    // Where c = 1, the other factor c - 1 is 0: undecided, though x₁ = 4 can't be h · 0.
    expect(run4(instance4(factor), { x: [1n, 4n, 5n] })).toEqual(["determinacy accepts.x[0]"]);
    const numerator = `contract: {for_some: {c: {domain: int}, h: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$sub, c, 2]], [$ratio, [$sub, c, 1], h], [$add, h, c]]}}`;
    // Where c = 1, the numerator c - 1 of a $ratio whose divisor holds h is 0: undecided.
    expect(run4(instance4(numerator), { x: [1n, 1n, 5n] })).toEqual(["determinacy accepts.x[0]"]);
  });

  it("refutes a case by a zero quotient where the numerator is nonzero, and leaves it undecided where it is 0", () => {
    const nonzero = `contract: {for_some: {c: {domain: int}, h: {domain: rat, gt: 0}}, accepts: {x: [[$abs, c], [$add, [$ratio, 6, h], [$mul, -1, c], 1], [$mul, 2, [$add, h, c]]]}}`;
    // c = 2 or c = -2: where c = -2, 6 / h must be 0, which no h gives.
    expect(run4(instance4(nonzero), { x: [2n, 3n, 7n] })).toEqual(["c=2", "h=3/2"]);
    // conformance/levels/l4/undecided_zero_quotient/: c = 1 or c = -1; where c = 1, (c - 1) / h must be 0, and is, for
    // every h.
    const zero = `contract: {for_some: {c: {domain: int}, h: {domain: int, ge: 1}}, accepts: {x: [[$abs, c], [$add, [$ratio, [$add, c, -1], h], [$mul, -1, c], 2], [$pow, h, c]]}}`;
    for (const inst of [instance4(zero), instance5(zero)]) {
      expect(run4(inst, { x: [1n, 1n, 1n] })).toEqual(["determinacy accepts.x[0]"]);
    }
  });

  it("leaves a case whose block is singular undecided", () => {
    const block = (c: string) =>
      `contract: {for_some: {c: ${c}, a: {domain: rat}, b: {domain: rat}}, accepts: {x: [[$abs, [$sub, c, 2]], [$add, a, [$mul, c, b]], [$add, a, b]]}}`;
    // c = 3 or c = 1, where the block's coefficients are those of a + b twice.
    expect(run4(instance4(block("{domain: int}")), { x: [1n, 3n, 3n] })).toEqual(["determinacy accepts.x[0]"]);
    // With c = 1 refuted by c's membership, the case that holds is accepted.
    expect(run4(instance4(block("{domain: int, ge: 2}")), { x: [1n, 3n, 3n] })).toEqual(["c=3", "a=3", "b=0"]);
  });

  it("leaves a variable with no clean value in an undecided case neither forced nor inadmissible", () => {
    // conformance/levels/l4/undecided_none_holds/: w = 7 leaves h's factor w - 7 at 0, undecided; w = 1 gives h = -1, refuted.
    const text = `contract: {for_some: {w: {domain: int, ge: 1}, h: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$sub, w, 4]], [$mul, h, [$sub, w, 7]]]}}`;
    expect(run4(instance4(text), { x: [3n, 6n] })).toEqual(["cases accepts.x[0]", "forced ", "inadmissible "]);
  });

  it("agrees with forward evaluation of the witness it gives, for any contract L4 solves", async () => {
    let split = 0;
    await fc.assert(
      fc.property(fc.oneof(arbL4CaseText, arbL3CaseText), (text) => {
        const r = tryResolvePublic(text);
        fc.pre(r !== undefined);
        const t = compile(r, L4);
        fc.pre(t.determination.outcome === "solvable");
        const params = firstValues(r);
        const o = instantiate(t, params);
        fc.pre(o.outcome === "instantiated");
        for (const inv of r.invocations) {
          const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
          const out = invoke(o.instance, shapes);
          if (out.outcome !== "accepted") continue;
          if (o.instance.cases.length > 1) split++;
          const w = out.solution.witness;
          expect([...w.keys()]).toEqual(r.system.variables.map((v) => v.name));
          const ev = new Evaluator(r.system, { param: (n) => params.get(n), variable: (n) => w.get(n) });
          for (const v of r.system.variables) expect(v.membership.contains(w.get(v.name) as Rat)).toBe(true);
          for (const shape of r.system.accepts) {
            shape.dims.forEach((d, i) => {
              expect(ev.term(d)?.toString()).toBe(shapes.get(shape.name)?.[i]?.toString());
            });
          }
          expect(r.system.rules.every((rule) => ev.rel(rule.rel) === true)).toBe(true);
          for (const shape of r.system.yields) {
            expect(out.solution.shapes.get(shape.name)?.map(String)).toEqual(shape.dims.map((d) => String(ev.term(d))));
          }
        }
      }),
      { numRuns: 300 },
    );
    // Calls accepted by one case of several occur.
    expect(split).toBeGreaterThan(0);
  });

  it("accepts the shapes a witness chosen first gives, with that witness, or finds another case that holds too", async () => {
    const seen = { accepted: 0, ambiguous: 0 };
    await fc.assert(
      fc.property(
        arbL4CaseText,
        fc.array(fc.integer({ min: -3, max: 12 }), { minLength: 5, maxLength: 5 }),
        (text, xs) => {
          const r = tryResolvePublic(text);
          fc.pre(r !== undefined);
          const t = compile(r, L4);
          fc.pre(t.determination.outcome === "solvable");
          const params = firstValues(r);
          const o = instantiate(t, params);
          fc.pre(o.outcome === "instantiated");
          const s = r.system;
          const chosen = new Map(s.variables.map((v, i) => [v.name, Rat.of(BigInt(xs[i] as number))]));
          const ev = new Evaluator(s, { param: (n) => params.get(n), variable: (n) => chosen.get(n) });
          fc.pre(s.variables.every((v) => v.membership.contains(chosen.get(v.name) as Rat)));
          const dimOk = (x: Rat | undefined) => x !== undefined && Membership.INT_GE_1.contains(x);
          const shapes = new Map(s.accepts.map((a) => [a.name, a.dims.map((dim) => ev.term(dim))]));
          fc.pre([...shapes.values()].every((dims) => dims.every(dimOk)));
          fc.pre(s.yields.every((y) => y.dims.every((dim) => dimOk(ev.term(dim)))));
          fc.pre(s.rules.every((rule) => ev.rel(rule.rel) === true));
          fc.pre(
            [...s.implied, ...s.call].every((q) => {
              if (!q.guards.every((g) => ev.rel(g) === true)) return true;
              const v = ev.term(q.operand);
              return v !== undefined && q.membership.contains(v);
            }),
          );
          const out = invoke(o.instance, shapes as Map<string, Rat[]>);
          const split = new Set(o.instance.cases.flatMap((c) => c.choices.map((x) => x.term)));
          if (out.outcome === "rejected") {
            // The chosen witness's case holds: so does another, or another is undecided, and they part at a split term.
            expect(out.failures.map((f) => f.check)).toEqual(["determinacy"]);
            expect(split.has(out.failures[0]?.at ?? "")).toBe(true);
            seen.ambiguous++;
            return;
          }
          for (const v of s.variables) {
            expect(out.solution.witness.get(v.name)?.toString()).toBe(chosen.get(v.name)?.toString());
          }
          seen.accepted++;
        },
      ),
      { numRuns: 300 },
    );
    expect(seen.accepted, JSON.stringify(seen)).toBeGreaterThan(0);
    expect(seen.ambiguous, JSON.stringify(seen)).toBeGreaterThan(0);
  });
});

const L5: Profile = { level: "L5", extensions: [] };

function instance5(text: string, params: Record<string, bigint> = {}): ProcessInstance {
  const t = compile(resolvedCase(text), L5);
  const o = instantiate(t, new Map(Object.entries(params).map(([k, v]) => [k, Rat.of(v)])));
  if (o.outcome !== "instantiated") throw new Error(JSON.stringify(o));
  return o.instance;
}

describe("invoke at L5", () => {
  it("solves by a root and a log, and fails as inverse at the power where there is no exact one (spec/levels.md, L5)", () => {
    // conformance/levels/l5/powers/.
    const inst = instance5(
      "contract: {for_some: {h: {domain: int, ge: 1}, n: {domain: int}}, accepts: {a: [[$pow, h, 2], [$pow, 2, n]]}}",
    );
    expect(run(inst, { a: [9n, 8n] })).toEqual(["h=3", "n=3"]);
    expect(run(inst, { a: [7n, 8n] })).toEqual(["inverse accepts.a[0] 7"]);
    expect(run(inst, { a: [9n, 6n] })).toEqual(["inverse accepts.a[1] 6"]);
    expect(run(inst, { a: [7n, 6n] })).toEqual(["inverse accepts.a[0] 7", "inverse accepts.a[1] 6"]);
  });

  it("takes an even root's sign from the base's membership, and a reciprocal's root for a negative exponent", () => {
    // conformance/levels/l5/roots/.
    const text = `
contract:
  for_some:
    h: {domain: int, le: -1}
    w: {domain: int}
    c: {domain: int}
    r: {domain: rat, gt: 0}
    f: {domain: rat, ge: 0}
  let:
    s: {be: [$add, w, 1], domain: int, ge: 0}
  accepts:
    x: [[$add, [$pow, h, 2], 1], [$pow, s, 2], [$add, [$pow, c, 3], 10], [$add, [$pow, r, -2], 1], [$mul, 9, [$pow, f, 2]]]
`;
    const inst = instance5(text);
    expect(run(inst, { x: [10n, 16n, 2n, 5n, 4n] })).toEqual(["h=-3", "c=-2", "r=1/2", "f=2/3"]);
    // 15 is no square, and the reciprocal of 0 has no value.
    expect(run(inst, { x: [10n, 15n, 2n, 1n, 4n] })).toEqual([
      "inverse accepts.x[1] 15",
      "inverse accepts.x[3].$add[0] 0",
    ]);
  });

  it("checks a requirement read at the call, as membership at its operand, and stops the way there", () => {
    // conformance/levels/l5/call_time_powers/.
    const text = `contract: {for_some: {k: {domain: int}, c: {domain: int}, w: {domain: int}, n: {domain: int}}, accepts: {x: [k, c, [$pow, w, k], [$pow, c, n]]}}`;
    const inst = instance5(text);
    expect(run(inst, { x: [3n, 2n, 8n, 16n] })).toEqual(["k=3", "c=2", "w=2", "n=4"]);
    expect(run(inst, { x: [2n, 2n, 4n, 16n] })).toEqual(["membership accepts.x[2].$pow[1] 2"]);
    expect(run(inst, { x: [3n, 1n, 8n, 1n] })).toEqual(["membership accepts.x[3].$pow[0] 1"]);
    // A value with no root, under a requirement that fails, is not reported: the way stops at the requirement.
    expect(run(inst, { x: [2n, 1n, 5n, 3n] })).toEqual([
      "membership accepts.x[2].$pow[1] 2",
      "membership accepts.x[3].$pow[0] 1",
    ]);
  });

  it("reports no inverse that reads a tainted value", () => {
    // k = 5/2 fails its membership, and taints the root that reads it.
    const text = `contract: {for_some: {k: {domain: int}, w: {domain: int, ge: 1}}, accepts: {x: [[$mul, 2, k], [$pow, w, k]]}}`;
    expect(run(instance5(text), { x: [5n, 7n] })).toEqual(["membership for_some.k 5/2"]);
    expect(run(instance5(text), { x: [4n, 7n] })).toEqual(["inverse accepts.x[1] 7"]);
  });

  it("agrees with forward evaluation of the witness it gives, for any contract L5 solves", async () => {
    let powers = 0;
    await fc.assert(
      fc.property(fc.oneof(arbL5CaseText, arbL4CaseText), (text) => {
        const r = tryResolvePublic(text);
        fc.pre(r !== undefined);
        const t = compile(r, L5);
        fc.pre(t.determination.outcome === "solvable");
        const params = firstValues(r);
        const o = instantiate(t, params);
        fc.pre(o.outcome === "instantiated");
        const inverts = o.instance.cases.some((c) =>
          c.bindings.some((b) => b.way.steps.some((x) => x.node.op === "$pow")),
        );
        for (const inv of r.invocations) {
          const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
          const out = invoke(o.instance, shapes);
          if (out.outcome !== "accepted") continue;
          if (inverts) powers++;
          const w = out.solution.witness;
          const ev = new Evaluator(r.system, { param: (n) => params.get(n), variable: (n) => w.get(n) });
          for (const v of r.system.variables) expect(v.membership.contains(w.get(v.name) as Rat)).toBe(true);
          for (const shape of r.system.accepts) {
            shape.dims.forEach((d, i) => {
              expect(ev.term(d)?.toString()).toBe(shapes.get(shape.name)?.[i]?.toString());
            });
          }
          expect(r.system.rules.every((rule) => ev.rel(rule.rel) === true)).toBe(true);
          for (const shape of r.system.yields) {
            expect(out.solution.shapes.get(shape.name)?.map(String)).toEqual(shape.dims.map((d) => String(ev.term(d))));
          }
        }
      }),
      { numRuns: 400 },
    );
    // Calls accepted through a root or a log occur.
    expect(powers).toBeGreaterThan(0);
  });

  it("gives back a witness chosen first, unless another case holds or is undecided, or an inversion's need fails", async () => {
    const seen = { accepted: 0, powers: 0, ambiguous: 0, needs: 0 };
    await fc.assert(
      fc.property(
        arbL5CaseText,
        fc.array(fc.integer({ min: -4, max: 6 }), { minLength: 5, maxLength: 5 }),
        (text, xs) => {
          const r = tryResolvePublic(text);
          fc.pre(r !== undefined);
          const t = compile(r, L5);
          fc.pre(t.determination.outcome === "solvable");
          const params = firstValues(r);
          const o = instantiate(t, params);
          fc.pre(o.outcome === "instantiated");
          const s = r.system;
          const chosen = new Map(s.variables.map((v, i) => [v.name, Rat.of(BigInt(xs[i] as number))]));
          const ev = new Evaluator(s, { param: (n) => params.get(n), variable: (n) => chosen.get(n) });
          fc.pre(s.variables.every((v) => v.membership.contains(chosen.get(v.name) as Rat)));
          fc.pre(
            s.syms.every((x) => {
              const v = ev.sym(x.name);
              return v !== undefined && (x.membership?.contains(v) ?? true);
            }),
          );
          const dimOk = (x: Rat | undefined) => x !== undefined && Membership.INT_GE_1.contains(x);
          const shapes = new Map(s.accepts.map((a) => [a.name, a.dims.map((dim) => ev.term(dim))]));
          fc.pre([...shapes.values()].every((dims) => dims.every(dimOk)));
          fc.pre(s.yields.every((y) => y.dims.every((dim) => dimOk(ev.term(dim)))));
          fc.pre(s.rules.every((rule) => ev.rel(rule.rel) === true));
          fc.pre(
            [...s.implied, ...s.call].every((q) => {
              if (!q.guards.every((g) => ev.rel(g) === true)) return true;
              const v = ev.term(q.operand);
              return v !== undefined && q.membership.contains(v);
            }),
          );
          const out = invoke(o.instance, shapes as Map<string, Rat[]>);
          const split = new Set(o.instance.cases.flatMap((c) => c.choices.map((x) => x.term)));
          const needs = new Set(
            o.instance.cases.flatMap((c) =>
              c.bindings.flatMap((b) =>
                b.way.steps.flatMap((x) => stepRequirements(x).map((q) => requirementAt(x, q))),
              ),
            ),
          );
          if (out.outcome === "rejected") {
            if (out.failures.length === 1 && out.failures[0]?.check === "determinacy") {
              // The chosen witness's case holds: so does another, or another is undecided, and they part at a split
              // term.
              expect(split.has(out.failures[0]?.at ?? "")).toBe(true);
              seen.ambiguous++;
              return;
            }
            // Or an inversion's requirement, read at the call, fails: the contract can't be solved that way, in every
            // case, or in the chosen witness's case, while every other fails, whatever it reports.
            if (out.failures[0]?.check === "cases") expect(split.has(out.failures[0].at)).toBe(true);
            else for (const f of out.failures) expect(`${f.check} ${needs.has(f.at)}`).toBe("membership true");
            seen.needs++;
            return;
          }
          // A solve accepts only with the input's one solution, and the chosen witness is one.
          for (const v of s.variables) {
            expect(out.solution.witness.get(v.name)?.toString()).toBe(chosen.get(v.name)?.toString());
          }
          seen.accepted++;
          if (o.instance.cases.some((c) => c.bindings.some((b) => b.way.steps.some((x) => x.node.op === "$pow")))) {
            seen.powers++;
          }
        },
      ),
      { numRuns: 400 },
    );
    expect(seen.powers, JSON.stringify(seen)).toBeGreaterThan(0);
    expect(seen.needs, JSON.stringify(seen)).toBeGreaterThan(0);
  }, 60000);
});

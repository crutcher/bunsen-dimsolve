import { describe, expect, it } from "vitest";
import { instantiate } from "./instantiate.js";
import { Rat } from "./rational.js";
import { compile, type DeterminacyItem, type ProcessTemplate } from "./template.js";
import { resolvedCase } from "./testing/cases.js";

const REFUSALS = `
contract:
  params:
    tile: {domain: int, ge: 1}
    pad:  {domain: int, ge: 0}
    k:    {domain: int}
  for_some:
    h: {domain: rat}
  rules:
    fits: (= tile (* 4 (+ pad 1)))
  requires:
    whole: {term: (/ tile 8), domain: int}
  accepts:
    a: [h, (/ h k)]
instances: {base: {tile: 8, pad: 1, k: 2}}
`;

function outcome(t: ProcessTemplate, values: Record<string, bigint>) {
  const o = instantiate(t, new Map(Object.entries(values).map(([k, v]) => [k, Rat.of(v)])));
  return o.outcome === "refused" ? `${o.check} ${o.at}${"value" in o ? ` ${o.value}` : ""}` : o.outcome;
}

describe("instantiate", () => {
  const t = compile(resolvedCase(REFUSALS), { level: "L0", extensions: [] });

  it("checks the parameter domain in the spec's order, and reports the first failure", () => {
    expect(outcome(t, { tile: 8n, pad: 1n, k: 2n })).toBe("instantiated");
    expect(outcome(t, { tile: 0n, pad: -1n, k: 2n })).toBe("membership $values.pad -1");
    expect(outcome(t, { tile: 4n, pad: 1n, k: 0n })).toBe("rule contract.rules.fits");
    expect(outcome(t, { tile: 12n, pad: 2n, k: 2n })).toBe("membership contract.requires.whole 3/2");
    expect(outcome(t, { tile: 8n, pad: 1n, k: 0n })).toBe("membership contract.accepts.a[1]/1 0");
  });

  it("passes over a check whose terms have no value, and reports the implied rule inside it", () => {
    const text = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}}
  rules: {r: (= (/ 1 k) 1)}
  accepts: {a: [h]}
instances: {i: {k: 0}}
`;
    const u = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(outcome(u, { k: 0n })).toBe("membership contract.rules.r/0/1 0");
  });

  it("refuses a parameter-time node past the bound, with the implied rules in term-path order, its bound first", () => {
    const text = `
contract:
  params: {t: {domain: int, ge: 0}, u: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}}
  let: {s: {be: (^ 2 t), domain: int, ge: 1}}
  rules: {r: (< (* t t t) h)}
  accepts:
    a: [h, (* h (^ 2 t)), (* h s)]
    b: [(* h (/ 1 u)), (* h (if (> u 1) (^ 3 t) 1))]
instances: {i: {t: 0, u: 1}}
`;
    const u = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(outcome(u, { t: 60n, u: 0n })).toBe("bound contract.accepts.a[1]/1");
    expect(outcome(u, { t: 40n, u: 0n })).toBe("membership contract.accepts.b[0]/1/1 0");
    expect(outcome(u, { t: 40n, u: 1n })).toBe("instantiated");
    expect(outcome(u, { t: 40n, u: 2n })).toBe("bound contract.accepts.b[1]/1/1");
    expect(outcome(u, { t: 300000n, u: 2n })).toBe("bound contract.accepts.a[1]/1");
    expect(outcome(u, { t: 300000n, u: 1n })).toBe("bound contract.accepts.a[1]/1");
  });
});

describe("instantiate at L1", () => {
  // l1/requirements.yaml, with a second quotient over a parameter.
  const text = `
contract:
  params: {tile: {domain: int}, scale: {domain: int, ge: 1}, k: {domain: rat}, j: {domain: rat}}
  for_some: {h: {domain: rat}, n: {domain: rat}, s: {domain: rat}, q: {domain: rat}, p: {domain: rat}, m: {domain: rat}}
  rules: {after: (= n (+ h 1)), ratio: (= (/ 6 q) k), more: (= m (* n 2)), other: (= (+ (/ 1 p) 1) j)}
  accepts: {a: [(* h tile), (* s scale)]}
instances: {i: {tile: 1, scale: 1, k: 1, j: 1}}
`;
  const t = compile(resolvedCase(text), { level: "L1", extensions: [] });
  const values = { tile: 4n, scale: 2n, k: 3n, j: 3n };

  it("publishes the determinacy conditions, and marks what the cover rule leaves out", () => {
    const show = (i: DeterminacyItem) =>
      i.kind === "requirement" ? `${i.requirement.at}${i.pruned ? " pruned" : ""}` : `block ${i.block.unknowns}`;
    expect(t.template.determinacy?.map(show)).toEqual(["contract.accepts.a[0]/1", "contract.accepts.a[1]/1 pruned"]);
  });

  it("is undetermined when a condition fails, with the variables defined from those it frees, directly or not", () => {
    expect(instantiate(t, new Map(Object.entries({ ...values, tile: 0n }).map(([k, v]) => [k, Rat.of(v)])))).toEqual({
      outcome: "undetermined",
      free: ["h", "m", "n"],
    });
    expect(outcome(t, values)).toBe("instantiated");
  });

  it("is vacuous when a quotient whose divisor is solved for must be 0, at the first in path order", () => {
    expect(instantiate(t, new Map(Object.entries({ ...values, k: 0n }).map(([k, v]) => [k, Rat.of(v)])))).toEqual({
      outcome: "vacuous",
      at: "contract.rules.ratio/0",
    });
    // (+ (/ 1 p) 1) = 1: the quotient must be 0.
    const both = new Map(Object.entries({ ...values, k: 0n, j: 1n }).map(([k, v]) => [k, Rat.of(v)]));
    expect(instantiate(t, both)).toEqual({ outcome: "vacuous", at: "contract.rules.other/0/0" });
  });

  it("settles the determinacy conditions before vacuity", () => {
    const both = new Map(Object.entries({ ...values, tile: 0n, k: 0n }).map(([k, v]) => [k, Rat.of(v)]));
    expect(instantiate(t, both).outcome).toBe("undetermined");
  });
});

describe("instantiate at L2", () => {
  const text = `
contract:
  params: {k: {domain: int}, d: {domain: rat}}
  for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat}, s: {domain: rat}, t: {domain: rat}, z: {domain: rat}}
  rules: {sum: (= n (+ h w)), other: (= z 1)}
  accepts: {a: [(+ h (* k w)), (- (/ h d) w)], p: [(+ s (* n t)), (- s t)], q: [(+ (* 2 w) h), z]}
instances: {i: {k: 1, d: 1}}
`;
  const t = compile(resolvedCase(text), { level: "L2", extensions: [] });
  const at = (k: bigint, d = 1n) =>
    instantiate(
      t,
      new Map([
        ["k", Rat.of(k)],
        ["d", Rat.of(d)],
      ]),
    );

  it("publishes a block over parameters as a block condition, in path order with the requirements", () => {
    const show = (i: DeterminacyItem) =>
      i.kind === "requirement" ? i.requirement.at : `block ${i.block.equations.map((e) => e.at).join(" ")}`;
    expect(t.template.determinacy?.map(show)).toEqual(["block contract.accepts.a[0] contract.accepts.a[1]"]);
  });

  it("is undetermined where a block condition's block is singular, with the variables defined from it", () => {
    expect(at(1n)).toMatchObject({ outcome: "instantiated" });
    // k = −1: a₀ and a₁ are singular; n reads h and w, the block of p reads n, and q₀ is a check that reads them.
    expect(at(-1n)).toEqual({ outcome: "undetermined", free: ["h", "n", "s", "t", "w"] });
  });

  it("settles a block condition whose equations read a bound variable outside their coefficients", () => {
    // h is bound at the call, so a₀'s rest is not known here; its coefficients, over p, are.
    const t2 = compile(
      resolvedCase(`
contract:
  params: {p: {domain: int}}
  for_some: {h: {domain: rat}, w: {domain: rat}, c: {domain: rat}}
  accepts: {x: [(+ (* 0 h) w (* (+ p 2) c)), (+ h 1), (+ h (* 2 w) (* 2 c))]}
instances: {i: {p: 0}}
`),
      { level: "L2", extensions: [] },
    );
    expect(instantiate(t2, new Map([["p", Rat.of(-1n)]]))).toEqual({ outcome: "undetermined", free: ["c", "w"] });
    expect(instantiate(t2, new Map([["p", Rat.ZERO]])).outcome).toBe("instantiated");
  });

  it("settles a block condition on its determinant, though a coefficient is written with a bound variable", () => {
    // conformance/l2/stage.yaml: (+ k (- n n)) is k, so the determinant, −1 − k, is known here.
    const t2 = compile(
      resolvedCase(`
contract:
  params: {k: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: int}, w: {domain: int}}
  accepts: {m: [n], a: [(+ h (* (+ k (- n n)) w)), (- h w)]}
instances: {i: {k: 1}}
`),
      { level: "L2", extensions: [] },
    );
    expect(instantiate(t2, new Map([["k", Rat.of(-1n)]]))).toEqual({ outcome: "undetermined", free: ["h", "w"] });
    expect(instantiate(t2, new Map([["k", Rat.ONE]])).outcome).toBe("instantiated");
  });

  it("refuses a divisor of 0 in a coefficient by its implied rule, before the block is settled", () => {
    expect(at(-1n, 0n)).toEqual({
      outcome: "refused",
      check: "membership",
      at: "contract.accepts.a[1]/0/1",
      value: Rat.ZERO,
    });
  });
});

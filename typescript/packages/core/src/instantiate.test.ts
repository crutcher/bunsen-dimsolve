import { describe, expect, it } from "vitest";
import { instantiate } from "./instantiate.js";
import { invoke } from "./invoke.js";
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
    fits: [$eq, tile, [$mul, 4, [$add, pad, 1]]]
  requires:
    whole: {term: [$ratio, tile, 8], domain: int}
  accepts:
    a: [h, [$ratio, h, k]]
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
    expect(outcome(t, { tile: 4n, pad: 1n, k: 0n })).toBe("rule rules.fits");
    expect(outcome(t, { tile: 12n, pad: 2n, k: 2n })).toBe("membership requires.whole 3/2");
    expect(outcome(t, { tile: 8n, pad: 1n, k: 0n })).toBe("membership accepts.a[1].$ratio[1] 0");
  });

  it("finds caller values that break the format invalid: a parameter missing or unknown, a value past the bound", () => {
    const at = (values: Record<string, Rat>) => instantiate(t, new Map(Object.entries(values)));
    expect(at({ tile: Rat.of(8n), pad: Rat.ONE })).toEqual({
      outcome: "invalid",
      problems: [{ at: "$values", code: "given_mismatch", message: expect.any(String) }],
    });
    const wrong = at({ tile: Rat.of(1n, 2n ** 53n), pad: Rat.ONE, k: Rat.of(2n), kk: Rat.ONE });
    expect(wrong.outcome === "invalid" && wrong.problems.map((p) => `${p.at} ${p.code}`)).toEqual([
      "$values.kk given_mismatch",
      "$values.tile bound",
    ]);
    // A value past the bound is invalid before the membership it breaks refuses it.
    expect(outcome(t, { tile: 2n ** 53n, pad: -1n, k: 2n })).toBe("invalid");
  });

  it("passes over a check whose terms have no value, and reports the implied rule inside it", () => {
    const text = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}}
  rules: {r: [$eq, [$ratio, 1, k], 1]}
  accepts: {a: [h]}
instances: {i: {k: 0}}
`;
    const u = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(outcome(u, { k: 0n })).toBe("membership rules.r.$eq[0].$ratio[1] 0");
  });

  it("refuses a parameter-time node past the bound, with the implied rules in term-path order, its bound first", () => {
    const text = `
contract:
  params: {t: {domain: int, ge: 0}, u: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}}
  let: {s: {be: [$pow, 2, t], domain: int, ge: 1}}
  rules: {r: [$lt, [$mul, t, t, t], h]}
  accepts:
    a: [h, [$mul, h, [$pow, 2, t]], [$mul, h, s]]
    b: [[$mul, h, [$ratio, 1, u]], [$mul, h, [$if, [$gt, u, 1], [$pow, 3, t], 1]]]
instances: {i: {t: 0, u: 1}}
`;
    const u = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(outcome(u, { t: 60n, u: 0n })).toBe("bound accepts.a[1].$mul[1]");
    expect(outcome(u, { t: 40n, u: 0n })).toBe("membership accepts.b[0].$mul[1].$ratio[1] 0");
    expect(outcome(u, { t: 40n, u: 1n })).toBe("instantiated");
    expect(outcome(u, { t: 40n, u: 2n })).toBe("bound accepts.b[1].$mul[1].$if[1]");
    expect(outcome(u, { t: 300000n, u: 2n })).toBe("bound accepts.a[1].$mul[1]");
    expect(outcome(u, { t: 300000n, u: 1n })).toBe("bound accepts.a[1].$mul[1]");
  });
});

describe("instantiate at L1", () => {
  // levels/l1/determinacy_conditions, with a second quotient over a parameter, and n marked public.
  const text = `
contract:
  params: {tile: {domain: int}, scale: {domain: int, ge: 1}, k: {domain: rat}, j: {domain: rat}}
  for_some: {h: {domain: rat}, n: {domain: rat, witness: public}, s: {domain: rat}, q: {domain: rat}, p: {domain: rat}, m: {domain: rat}}
  rules: {after: [$eq, n, [$add, h, 1]], ratio: [$eq, [$ratio, 6, q], k], more: [$eq, m, [$mul, n, 2]], other: [$eq, [$add, [$ratio, 1, p], 1], j]}
  accepts: {a: [[$mul, h, tile], [$mul, s, scale]]}
instances: {i: {tile: 1, scale: 1, k: 1, j: 1}}
`;
  const t = compile(resolvedCase(text), { level: "L1", extensions: [] });
  const values = { tile: 4n, scale: 2n, k: 3n, j: 3n };

  it("publishes the determinacy conditions, and marks what the cover rule leaves out", () => {
    const show = (i: DeterminacyItem) =>
      i.kind === "requirement" ? `${i.requirement.at}${i.pruned ? " pruned" : ""}` : `block ${i.block.unknowns}`;
    expect(t.template.determinacy?.map(show)).toEqual(["accepts.a[0].$mul[1]", "accepts.a[1].$mul[1] pruned"]);
  });

  it("is unsolvable when a condition fails, with the public variables defined from those it frees, directly or not", () => {
    // m, defined from n, is freed too, but it is internal, so it isn't named.
    expect(instantiate(t, new Map(Object.entries({ ...values, tile: 0n }).map(([k, v]) => [k, Rat.of(v)])))).toEqual({
      outcome: "unsolvable",
      free: ["h", "n"],
    });
    expect(outcome(t, values)).toBe("instantiated");
  });

  it("refuses as vacuous when a quotient whose divisor is solved for must be 0, at the first in path order", () => {
    expect(instantiate(t, new Map(Object.entries({ ...values, k: 0n }).map(([k, v]) => [k, Rat.of(v)])))).toEqual({
      outcome: "refused",
      check: "vacuous",
      at: "rules.ratio.$eq[0]",
    });
    // [$add, [$ratio, 1, p], 1] = 1: the quotient must be 0.
    const both = new Map(Object.entries({ ...values, k: 0n, j: 1n }).map(([k, v]) => [k, Rat.of(v)]));
    expect(instantiate(t, both)).toEqual({ outcome: "refused", check: "vacuous", at: "rules.other.$eq[0].$add[0]" });
  });

  it("refuses no instance for a zero quotient over a numerator read at the call: the call decides", () => {
    // conformance/levels/l1/vacuous_numerator/: (n - 6) / h = 0 holds for every h where n = 6.
    const t1 = compile(
      resolvedCase(`
contract:
  params: {u: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat, witness: public}}
  rules: {r: [$eq, [$ratio, [$sub, n, 6], h], u]}
  accepts: {m: [n]}
instances: {i: {u: 0}}
`),
      { level: "L1", extensions: [] },
    );
    expect(outcome(t1, { u: 0n })).toBe("instantiated");
  });

  it("settles the determinacy conditions before vacuity", () => {
    const both = new Map(Object.entries({ ...values, tile: 0n, k: 0n }).map(([k, v]) => [k, Rat.of(v)]));
    expect(instantiate(t, both).outcome).toBe("unsolvable");
  });
});

describe("instantiate at L2", () => {
  const text = `
contract:
  params: {k: {domain: int}, d: {domain: rat}}
  for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat}, s: {domain: rat}, t: {domain: rat}, z: {domain: rat}}
  rules: {sum: [$eq, n, [$add, h, w]], other: [$eq, z, 1]}
  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, [$ratio, h, d], w]], p: [[$add, s, [$mul, n, t]], [$sub, s, t]], q: [[$add, [$mul, 2, w], h], z]}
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
    expect(t.template.determinacy?.map(show)).toEqual(["block accepts.a[0] accepts.a[1]"]);
  });

  it("is unsolvable where a block condition's block is singular, with the variables defined from it", () => {
    expect(at(1n)).toMatchObject({ outcome: "instantiated" });
    // k = −1: a₀ and a₁ are singular; n reads h and w, the block of p reads n, and q₀ is a check that reads them.
    expect(at(-1n)).toEqual({ outcome: "unsolvable", free: ["h", "n", "s", "t", "w"] });
  });

  it("settles a block condition whose equations read a bound variable outside their coefficients", () => {
    // h is bound at the call, so a₀'s rest is not known here; its coefficients, over p, are.
    const t2 = compile(
      resolvedCase(`
contract:
  params: {p: {domain: int}}
  for_some: {h: {domain: rat}, w: {domain: rat}, c: {domain: rat}}
  accepts: {x: [[$add, [$mul, 0, h], w, [$mul, [$add, p, 2], c]], [$add, h, 1], [$add, h, [$mul, 2, w], [$mul, 2, c]]]}
instances: {i: {p: 0}}
`),
      { level: "L2", extensions: [] },
    );
    expect(instantiate(t2, new Map([["p", Rat.of(-1n)]]))).toEqual({ outcome: "unsolvable", free: ["c", "w"] });
    expect(instantiate(t2, new Map([["p", Rat.ZERO]])).outcome).toBe("instantiated");
  });

  it("settles a block condition on its determinant, though a coefficient is written with a bound variable", () => {
    // conformance/levels/l2/cancelled_call_term: [$add, k, [$sub, n, n]] is k, so the determinant, −1 − k, is known here.
    const t2 = compile(
      resolvedCase(`
contract:
  params: {k: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: int}, w: {domain: int}}
  accepts: {m: [n], a: [[$add, h, [$mul, [$add, k, [$sub, n, n]], w]], [$sub, h, w]]}
instances: {i: {k: 1}}
`),
      { level: "L2", extensions: [] },
    );
    expect(instantiate(t2, new Map([["k", Rat.of(-1n)]]))).toEqual({ outcome: "unsolvable", free: ["h", "w"] });
    expect(instantiate(t2, new Map([["k", Rat.ONE]])).outcome).toBe("instantiated");
  });

  it("refuses a divisor of 0 in a coefficient by its implied rule, before the block is settled", () => {
    expect(at(-1n, 0n)).toEqual({
      outcome: "refused",
      check: "membership",
      at: "accepts.a[1].$sub[0].$ratio[1]",
      value: Rat.ZERO,
    });
  });
});

describe("instantiate at L4", () => {
  const L4 = { level: "L4", extensions: [] } as const;
  const compile4 = (text: string) => compile(resolvedCase(text), L4);
  const at = (t: ProcessTemplate, values: Record<string, bigint>) =>
    instantiate(t, new Map(Object.entries(values).map(([k, v]) => [k, Rat.of(v)])));
  const cases = (t: ProcessTemplate, values: Record<string, bigint>) => {
    const o = at(t, values);
    return o.outcome === "instantiated" ? o.instance.cases.map((c) => c.choices.map((x) => x.piece).join("")) : o;
  };

  // conformance/levels/l4/piecewise/: an if over pad, then an abs; s != 0 to solve h where [$le, pad, 0].
  const PIECEWISE = compile4(`
contract:
  params: {pad: {domain: int, ge: 0}, s: {domain: int}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}
  accepts: {x: [[$if, [$gt, pad, 0], [$add, h, [$mul, 2, pad]], [$mul, s, h]], [$abs, [$sub, w, 4]]]}
instances: {i: {pad: 1, s: 0}}
`);

  it("drops each case with a guard over parameters that is false, and keeps the rest in case order", () => {
    expect(cases(PIECEWISE, { pad: 1n, s: 0n })).toEqual(["00", "01"]);
    expect(cases(PIECEWISE, { pad: 0n, s: 1n })).toEqual(["10", "11"]);
  });

  it("checks a determinacy condition only in the cases left, and is unsolvable with the variables of each case where one fails", () => {
    // Where [$gt, pad, 0], nothing needs s: s = 0 is no condition's failure.
    expect(at(PIECEWISE, { pad: 1n, s: 0n }).outcome).toBe("instantiated");
    expect(at(PIECEWISE, { pad: 0n, s: 0n })).toEqual({ outcome: "unsolvable", free: ["h"] });
  });

  it("drops a case that holds for no input, and refuses the instance as vacuous when every case is dropped", () => {
    // The quotient [$ratio, 6, h] must be p where n > 0, and -p where the abs is negated: 0 when p is.
    const text = `
contract:
  params: {p: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat}}
  rules: {r: [$eq, [$if, [$gt, n, 0], [$ratio, 6, h], [$add, h, 1]], p]}
  accepts: {m: [n]}
instances: {i: {p: 1}}
`;
    expect(cases(compile4(text), { p: 1n })).toEqual(["0", "1"]);
    expect(cases(compile4(text), { p: 0n })).toEqual(["1"]);
    const both = compile4(text.replace("[$if, [$gt, n, 0], [$ratio, 6, h], [$add, h, 1]]", "[$abs, [$ratio, 6, h]]"));
    expect(cases(both, { p: 2n })).toEqual(["0", "1"]);
    expect(at(both, { p: 0n })).toEqual({ outcome: "refused", check: "vacuous", at: "rules.r.$eq[0].$abs[0]" });
  });

  it("drops no case for a zero quotient over a numerator read at the call, nor for a guard read there", () => {
    // conformance/levels/l4/vacuous_numerator/: where h > 5, (n - 6) / h must be u, and n is read at the call.
    const text = `
contract:
  params: {u: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat, witness: public}}
  rules: {r: [$eq, [$if, [$gt, h, 5], [$ratio, [$sub, n, 6], h], [$add, h, 1]], u]}
  accepts: {m: [n]}
instances: {i: {u: 0}}
`;
    expect(cases(compile4(text), { u: 0n })).toEqual(["0", "1"]);
    // conformance/levels/l4/free_union/: free is the union over the cases where a condition fails.
    const union = compile4(`
contract:
  params: {t: {domain: int}, u: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}}
  accepts:
    m: [n]
    a: [[$if, [$gt, n, 0], [$mul, t, h], [$mul, u, h]]]
    b: [[$if, [$gt, n, 0], [$mul, u, w], [$mul, t, w]]]
instances: {i: {t: 2, u: 1}}
`);
    expect(at(union, { t: 0n, u: 1n })).toEqual({ outcome: "unsolvable", free: ["h", "w"] });
    expect(cases(union, { t: 2n, u: 1n })).toEqual(["00", "01", "10", "11"]);
  });

  it("settles a block condition in its case, and passes over one with no value here", () => {
    // conformance/levels/l4/guarded_block/: the block where n > 1 is singular when d = -1; under d = 0 its determinant
    // has no value, and the divisor's requirement waits for the call.
    const t = compile4(`
contract:
  params: {d: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}}
  accepts: {m: [n], a: [[$if, [$gt, n, 1], [$add, h, [$mul, [$ratio, 1, d], w]], [$add, h, w]], [$sub, h, w]]}
instances: {i: {d: 2}}
`);
    expect(at(t, { d: -1n })).toEqual({ outcome: "unsolvable", free: ["h", "w"] });
    expect(cases(t, { d: 0n })).toEqual(["0", "1"]);
    expect(cases(t, { d: 2n })).toEqual(["0", "1"]);
  });
});

describe("instantiate at L5", () => {
  const L5 = { level: "L5", extensions: [] } as const;
  const at = (t: ProcessTemplate, values: Record<string, bigint>) =>
    instantiate(t, new Map(Object.entries(values).map(([k, v]) => [k, Rat.of(v)])));

  // conformance/levels/l5/parameter_powers/: h's sign is known, so k must be nonzero; w's isn't, so k must be odd; c must be
  // positive and not 1.
  const POWERS = compile(
    resolvedCase(`
contract:
  params: {k: {domain: int}, c: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int}, n: {domain: int}}
  accepts: {x: [[$pow, h, k], [$pow, w, k], [$pow, c, n]]}
instances: {odd: {k: 3, c: 2}}
`),
    L5,
  );

  it("publishes each power's requirement over parameters as a determinacy condition, with its membership", () => {
    const show = (d: DeterminacyItem) =>
      d.kind === "requirement"
        ? `${d.requirement.at} ${Object.values(d.requirement.membership.data()).join(" ")} ${d.pruned}`
        : "block";
    expect((POWERS.template.determinacy ?? []).map(show)).toEqual([
      "accepts.x[0].$pow[1] int 0 false",
      "accepts.x[1].$pow[1] int 2 1 false",
      "accepts.x[2].$pow[0] rat 0 1 false",
    ]);
  });

  it("is unsolvable where a power's condition fails, with what each failed inversion would bind free", () => {
    expect(at(POWERS, { k: 3n, c: 2n }).outcome).toBe("instantiated");
    expect(at(POWERS, { k: 2n, c: 2n })).toEqual({ outcome: "unsolvable", free: ["w"] });
    expect(at(POWERS, { k: 0n, c: 2n })).toEqual({ outcome: "unsolvable", free: ["h", "w"] });
    expect(at(POWERS, { k: 3n, c: 1n })).toEqual({ outcome: "unsolvable", free: ["n"] });
    // A negative exponent is nonzero and odd: only c fails.
    expect(at(POWERS, { k: -1n, c: 1n })).toEqual({ outcome: "unsolvable", free: ["n"] });
  });

  it("refuses no instance for a value with no root known at instantiate: the way down is checked at the call", () => {
    const t = compile(
      resolvedCase(`
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int, ge: 1}}
  rules: {sq: [$eq, [$pow, h, 2], k]}
  accepts: {x: [[$add, k, 1]]}
instances: {i: {k: 4}}
`),
      L5,
    );
    const o = at(t, { k: 7n });
    if (o.outcome !== "instantiated") throw new Error(o.outcome);
    expect(invoke(o.instance, new Map([["x", [Rat.of(8n)]]]))).toEqual({
      outcome: "rejected",
      failures: [{ check: "inverse", at: "rules.sq.$eq[0]", value: Rat.of(7n) }],
    });
  });
});

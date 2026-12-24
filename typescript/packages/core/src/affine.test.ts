import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import {
  affineForm,
  equationLinear,
  equationRest,
  isAffine,
  linearize,
  linearRest,
  numeric,
  Symbolic,
  timeOps,
} from "./affine.js";
import { equations } from "./determine.js";
import { openSystem } from "./divisions.js";
import { apply, Evaluator } from "./evaluate.js";
import { EXPONENT_LIMIT, Rat } from "./rational.js";
import { partKey, type System, type Term } from "./system.js";
import { resolvedCase } from "./testing/cases.js";

/** A system whose accepted dims are `dims`, over parameters k and d, variables h, w and n, and syms. */
function systemOf(dims: string[], lets = "{}"): System {
  const text = `
contract:
  params: {k: {domain: int}, d: {domain: rat}}
  for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat}}
  let: ${lets}
  accepts: {a: [${dims.join(", ")}]}
instances: {i: {k: 2, d: 3}}
`;
  return resolvedCase(text).system;
}

function dim(s: System, i = 0): Term {
  return s.accepts[0]?.dims[i] as Term;
}

const HW = new Set(["h", "w"]);

describe("isAffine", () => {
  it("takes $add, $sub, $neg, $mul with one factor holding an unknown, and $ratio with none in its divisor, through syms", () => {
    const s = systemOf(
      [
        "[$add, h, [$mul, k, w], 1]",
        "[$neg, [$sub, h, [$mul, 2, [$ratio, w, k]]]]",
        "[$mul, [$add, h, w], [$max, k, 1]]",
        "[$ratio, [$add, h, n], [$pow, k, 2]]",
        "s",
        "[$add, h, h]",
        "[$mul, [$sub, n, 1], h]",
        "[$max, k, n]",
      ],
      "{s: [$mul, 3, [$add, h, 1]]}",
    );
    for (const [i, d] of s.accepts[0]?.dims.entries() ?? []) expect(isAffine(s, d, HW), String(i)).toBe(true);
  });

  it("refuses a product of unknowns, an unknown in a divisor, and any other operator over one", () => {
    const s = systemOf(
      [
        "[$mul, h, w]",
        "[$mul, h, s]",
        "[$ratio, 1, h]",
        "[$max, h, 1]",
        "[$pow, h, 2]",
        "[$div, h, 2]",
        "[$if, [$gt, h, 0], h, 1]",
      ],
      "{s: [$add, w, 1]}",
    );
    for (const [i, d] of s.accepts[0]?.dims.entries() ?? []) expect(isAffine(s, d, HW), String(i)).toBe(false);
    // With w bound, h · w is affine in h.
    expect(isAffine(s, dim(s), new Set(["h"]))).toBe(true);
  });
});

describe("linearize", () => {
  it("sums each unknown's coefficients over its occurrences, and leaves the rest", () => {
    const s = systemOf(["[$add, [$mul, 2, h], [$ratio, [$sub, h, w], 4], n, 1]"], "{}");
    const ev = new Evaluator(s, { param: () => undefined, variable: (v) => (v === "n" ? Rat.of(5n) : undefined) });
    const f = linearize(
      s,
      dim(s),
      HW,
      numeric((t) => ev.term(t)),
    );
    expect(f?.coefs.get("h")?.toString()).toBe("9/4");
    expect(f?.coefs.get("w")?.toString()).toBe("-1/4");
    expect(f?.rest.toString()).toBe("6");
  });

  it("has no form where a leaf has no value, or a divisor is 0", () => {
    const s = systemOf(["[$add, h, n]", "[$ratio, h, k]"]);
    const ev = new Evaluator(s, { param: (p) => (p === "k" ? Rat.ZERO : undefined), variable: () => undefined });
    expect(
      linearize(
        s,
        dim(s, 0),
        HW,
        numeric((t) => ev.term(t)),
      ),
    ).toBeUndefined();
    expect(
      linearize(
        s,
        dim(s, 1),
        HW,
        numeric((t) => ev.term(t)),
      ),
    ).toBeUndefined();
  });
});

describe("affineForm", () => {
  it("gives coefficients as symbols, over the given value's symbol, leaving out those that are zero", () => {
    const s = systemOf(["[$add, h, [$mul, k, w], [$mul, [$sub, k, k], n]]", "[$sub, [$add, h, w], w]"]);
    const [e0, e1] = equations(s);
    const sym = new Symbolic(s);
    const unknowns = new Set(["h", "w", "n"]);
    const f = affineForm(sym, s, e0 as never, unknowns);
    expect([...(f?.keys() ?? [])].sort()).toEqual(["h", "w"]);
    expect(f?.get("w")?.toString()).toBe("-1*k");
    expect([...(affineForm(sym, s, e1 as never, unknowns)?.keys() ?? [])]).toEqual(["h"]);
  });

  it("multiplies out a power with a constant exponent, and takes any other term as one symbol, by its print", () => {
    const s = systemOf([
      "[$sub, [$mul, [$pow, k, 2], h], [$mul, k, k, h]]",
      "[$sub, [$mul, [$pow, k, d], h], [$mul, [$pow, k, d], h]]",
      "[$mul, [$max, k, d], h]",
    ]);
    const sym = new Symbolic(s);
    const [e0, e1, e2] = equations(s);
    expect(affineForm(sym, s, e0 as never, HW)?.size).toBe(0);
    expect(affineForm(sym, s, e1 as never, HW)?.size).toBe(0);
    expect(
      affineForm(sym, s, e2 as never, HW)
        ?.get("h")
        ?.toString(),
    ).toBe("-1*[$max, k, d]");
    expect(sym.term(dim(s, 2)).symbols()).toEqual(["[$max, k, d]", "h"]);
  });

  it("takes a term that reads only constants as its value, as at resolve", () => {
    const s = systemOf([
      "[$mul, [$max, 1, 2], h]",
      "[$mul, [$sub, [$max, 3, 4], 2], h]",
      "[$mul, [$sub, [$max, k, 1], [$max, k, 1]], h]",
    ]);
    const sym = new Symbolic(s);
    const [e0, e1, e2] = equations(s);
    expect(
      affineForm(sym, s, e0 as never, HW)
        ?.get("h")
        ?.toString(),
    ).toBe("-2");
    expect(
      affineForm(sym, s, e1 as never, HW)
        ?.get("h")
        ?.toString(),
    ).toBe("-2");
    // A term over a parameter is still a symbol: here one that cancels.
    expect(affineForm(sym, s, e2 as never, HW)?.size).toBe(0);
  });

  it("finds the stage of a determinant by its numerator in lowest terms", () => {
    const s = systemOf(["k", "n"]);
    const sym = new Symbolic(s);
    const [k, n] = [sym.term(dim(s, 0)), sym.term(dim(s, 1))];
    expect(sym.stage(k.mul(n).div(n) as never)).toBe("parameter");
    expect(sym.stage(k.div(n) as never)).toBe("parameter");
    expect(sym.stage(n.div(k) as never)).toBe("call");
    expect(sym.stage(n.div(n) as never)).toBe("constant");
  });

  it("is undefined for an equation that is not affine", () => {
    const s = systemOf(["[$mul, h, w]"]);
    expect(affineForm(new Symbolic(s), s, equations(s)[0] as never, HW)).toBeUndefined();
  });
});

describe("linearRest", () => {
  it("is the rest alone, the term's value with every unknown 0", () => {
    const s = systemOf(["[$add, [$mul, 2, h], [$ratio, [$sub, 7, w], 4]]", "[$mul, k, [$add, h, n, 1]]"]);
    const ev = new Evaluator(s, { param: (x) => (x === "k" ? Rat.of(2n) : undefined), variable: () => Rat.of(5n) });
    const ops = numeric((t) => ev.term(t));
    expect(linearRest(s, dim(s, 0), HW, ops)?.toString()).toBe("7/4");
    expect(linearRest(s, dim(s, 1), HW, ops)?.toString()).toBe("12");
  });

  it("gives the rest linearize gives, wherever linearize gives one, over generated affine equations", async () => {
    const leaf = fc.constantFrom("1", "2", "1/2", "k", "d", "n", "[$add, k, 1]", "[$sub, n, d]");
    const unknown = fc.constantFrom("h", "w");
    const arbTerm: fc.Arbitrary<string> = fc.letrec<{ t: string }>((tie) => ({
      t: fc.oneof(
        { depthSize: "small" },
        leaf,
        unknown,
        fc.tuple(tie("t"), tie("t")).map(([a, b]) => `[$add, ${a}, ${b}]`),
        fc.tuple(tie("t"), tie("t")).map(([a, b]) => `[$sub, ${a}, ${b}]`),
        tie("t").map((a) => `[$neg, ${a}]`),
        fc.tuple(leaf, tie("t")).map(([a, b]) => `[$mul, ${a}, ${b}]`),
        fc.tuple(tie("t"), leaf).map(([a, b]) => `[$ratio, ${a}, ${b}]`),
      ),
    })).t;
    const values = fc.record({ k: fc.integer({ min: -2, max: 2 }), d: fc.integer({ min: -2, max: 2 }) });
    let compared = 0;
    await fc.assert(
      fc.property(arbTerm, values, fc.integer({ min: 1, max: 9 }), (text, v, given) => {
        const s = systemOf([text]);
        const params = new Map([
          ["k", Rat.of(BigInt(v.k))],
          ["d", Rat.of(BigInt(v.d))],
        ]);
        const ev = new Evaluator(s, { param: (x) => params.get(x), variable: () => Rat.of(3n) });
        const ops = numeric((t) => ev.term(t));
        const eq = { kind: "dim", at: "a[0]", shape: "a", index: 0, expr: dim(s) } as const;
        const full = equationLinear(s, eq, HW, ops, Rat.of(BigInt(given)));
        const rest = equationRest(s, eq, HW, ops, Rat.of(BigInt(given)));
        expect(rest?.toString()).toBe(full?.rest.toString());
        if (full !== undefined) compared++;
        // Binding times walk the same terms: a form there is one wherever there is one in values.
        if (full !== undefined) expect(linearize(s, dim(s), HW, timeOps(s))).toBeDefined();
      }),
      { numRuns: 1000 },
    );
    expect(compared).toBeGreaterThan(100);
  });
});

describe("a division's term in an opened system", () => {
  it("is affine in its quotient or its remainder, a $ceil's with coefficient -1", () => {
    const r = resolvedCase(
      "contract: {for_some: {g: {domain: rat}}, accepts: {a: [[$add, [$mul, 2, [$ceil, g]], [$mod, [$neg, g], 1]]]}}",
    );
    const o = openSystem(r.system);
    const dim = o.accepts[0]?.dims[0] as Term;
    const q = partKey("quotient", "accepts.a[0].$add[0].$mul[1]");
    const m = partKey("remainder", "accepts.a[0].$add[0].$mul[1]");
    expect(isAffine(o, dim, new Set([q, m]))).toBe(true);
    const f = linearize(
      o,
      dim,
      new Set([q, m]),
      numeric((t) => (t.kind === "const" ? t.value : undefined)),
    );
    expect([f?.coefs.get(q)?.toString(), f?.coefs.get(m)?.toString(), f?.rest.toString()]).toEqual(["-2", "1", "0"]);
  });
});

describe("a power in a coefficient", () => {
  /** The symbolic value of `[$pow, k, e]`, and of `[$pow, d, e]` for a rational base, evaluated at a base. */
  function power(e: bigint, base: Rat): Rat | undefined {
    const s = systemOf([`[$mul, [$pow, ${base.isInteger() ? "k" : "d"}, ${e}], h]`]);
    const t = (dim(s) as Extract<Term, { kind: "op" }>).args[0] as Term;
    const f = new Symbolic(s).term(t);
    const at = () => base;
    const num = f.num.evaluate(at);
    const den = f.den.evaluate(at);
    return num === undefined || den === undefined ? undefined : num.div(den);
  }

  it("is its base past the exponent limit when the exponent is odd, and its base squared when it is even", () => {
    // spec/levels.md, L5: Coefficients. [$pow, k, 70] is k², [$pow, k, -71] is k, and within the limit it is multiplied out.
    const s = systemOf([
      "[$mul, [$pow, k, 70], h]",
      "[$mul, [$pow, k, -71], h]",
      "[$mul, [$pow, k, 52], h]",
      "[$mul, [$pow, k, -53], h]",
    ]);
    const sym = new Symbolic(s);
    const base = (i: number) => sym.term((dim(s, i) as Extract<Term, { kind: "op" }>).args[0] as Term).toString();
    expect([base(0), base(1), base(3)]).toEqual(["1*k^2", "1*k", "1*k"]);
    expect(base(2)).toBe("1*k^52");
  });

  it("is exact wherever the power is bounded, within the exponent limit and past it", async () => {
    const exponent = fc.oneof(
      fc.bigInt({ min: -EXPONENT_LIMIT, max: EXPONENT_LIMIT }),
      fc.bigInt({ min: EXPONENT_LIMIT + 1n, max: 200n }),
      fc.bigInt({ min: -200n, max: -EXPONENT_LIMIT - 1n }),
    );
    const base = fc.constantFrom(-2n, -1n, 0n, 1n, 2n, 3n).map((n) => Rat.of(n));
    const fraction = fc.constantFrom(Rat.of(1n, 2n), Rat.of(-3n, 2n));
    await fc.assert(
      fc.property(exponent, fc.oneof(base, fraction), (e, b) => {
        const forward = apply("$pow", [b, Rat.of(e)]);
        fc.pre(forward.kind === "value");
        if (forward.kind === "value") expect(power(e, b)?.toString()).toBe(forward.value.toString());
      }),
      { numRuns: 300 },
    );
  });
});

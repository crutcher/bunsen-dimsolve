import { describe, expect, it } from "vitest";
import { affineForm, isAffine, linearize, numeric, Symbolic } from "./affine.js";
import { equations } from "./determine.js";
import { Evaluator } from "./evaluate.js";
import { Rat } from "./rational.js";
import type { System, Term } from "./system.js";
import { resolvedCase } from "./testing/cases.js";

/** A system whose accepted dims are `dims`, over parameters k and d, variables h, w and n, and syms. */
function systemOf(dims: string[], lets = "{}"): System {
  const text = `
contract:
  params: {k: {domain: int}, d: {domain: rat}}
  for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat}}
  let: ${lets}
  accepts: {a: [${dims.map((x) => JSON.stringify(x)).join(", ")}]}
instances: {i: {k: 2, d: 3}}
`;
  return resolvedCase(text).system;
}

function dim(s: System, i = 0): Term {
  return s.accepts[0]?.dims[i] as Term;
}

const HW = new Set(["h", "w"]);

describe("isAffine", () => {
  it("takes +, -, neg, * with one factor holding an unknown, and / with none in its divisor, through syms", () => {
    const s = systemOf(
      [
        "(+ h (* k w) 1)",
        "(neg (- h (* 2 (/ w k))))",
        "(* (+ h w) (max k 1))",
        "(/ (+ h n) (^ k 2))",
        "s",
        "(+ h h)",
        "(* (- n 1) h)",
        "(max k n)",
      ],
      "{s: (* 3 (+ h 1))}",
    );
    for (const [i, d] of s.accepts[0]?.dims.entries() ?? []) expect(isAffine(s, d, HW), String(i)).toBe(true);
  });

  it("refuses a product of unknowns, an unknown in a divisor, and any other operator over one", () => {
    const s = systemOf(
      ["(* h w)", "(* h s)", "(/ 1 h)", "(max h 1)", "(^ h 2)", "(div h 2)", "(if (> h 0) h 1)"],
      "{s: (+ w 1)}",
    );
    for (const [i, d] of s.accepts[0]?.dims.entries() ?? []) expect(isAffine(s, d, HW), String(i)).toBe(false);
    // With w bound, h · w is affine in h.
    expect(isAffine(s, dim(s), new Set(["h"]))).toBe(true);
  });
});

describe("linearize", () => {
  it("sums each unknown's coefficients over its occurrences, and leaves the rest", () => {
    const s = systemOf(["(+ (* 2 h) (/ (- h w) 4) n 1)"], "{}");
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
    const s = systemOf(["(+ h n)", "(/ h k)"]);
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
    const s = systemOf(["(+ h (* k w) (* (- k k) n))", "(- (+ h w) w)"]);
    const [e0, e1] = equations(s);
    const sym = new Symbolic(s);
    const unknowns = new Set(["h", "w", "n"]);
    const f = affineForm(sym, s, e0 as never, unknowns);
    expect([...(f?.keys() ?? [])].sort()).toEqual(["h", "w"]);
    expect(f?.get("w")?.toString()).toBe("-1*k");
    expect([...(affineForm(sym, s, e1 as never, unknowns)?.keys() ?? [])]).toEqual(["h"]);
  });

  it("multiplies out a power with a constant exponent, and takes any other term as one symbol, by its print", () => {
    const s = systemOf(["(- (* (^ k 2) h) (* k k h))", "(- (* (^ k d) h) (* (^ k d) h))", "(* (max k d) h)"]);
    const sym = new Symbolic(s);
    const [e0, e1, e2] = equations(s);
    expect(affineForm(sym, s, e0 as never, HW)?.size).toBe(0);
    expect(affineForm(sym, s, e1 as never, HW)?.size).toBe(0);
    expect(
      affineForm(sym, s, e2 as never, HW)
        ?.get("h")
        ?.toString(),
    ).toBe("-1*(max k d)");
    expect(sym.term(dim(s, 2)).symbols()).toEqual(["(max k d)", "h"]);
  });

  it("takes a term that reads only constants as its value, as at resolve", () => {
    const s = systemOf(["(* (max 1 2) h)", "(* (- (max 3 4) 2) h)", "(* (- (max k 1) (max k 1)) h)"]);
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
    const s = systemOf(["(* h w)"]);
    expect(affineForm(new Symbolic(s), s, equations(s)[0] as never, HW)).toBeUndefined();
  });
});

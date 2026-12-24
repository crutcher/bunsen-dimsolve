import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { openSystem } from "./divisions.js";
import { apply, applyOperator } from "./evaluate.js";
import {
  findWay,
  invertBounded,
  invertStep,
  occurrences,
  requirementAt,
  stepRequirements,
  valuesDown,
} from "./invert.js";
import { BOUND, Rat } from "./rational.js";
import { type ArithOperator, type BindingTime, type OpTerm, partKey, type System, type Term } from "./system.js";
import { arbRat } from "./testing/arbitraries.js";
import { resolvedCase } from "./testing/cases.js";

/** A system whose one accepted dim is `dim`, over variables h and w, a parameter t, and the syms given. */
function system(dim: string, lets = "{}"): { system: System; dim: Term } {
  const r = resolvedCase(
    `contract: {params: {t: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}}, let: ${lets}, accepts: {a: [${dim}]}}\ninstances: {i: {t: 1}}`,
  );
  return { system: r.system, dim: r.system.accepts[0]?.dims[0] as Term };
}

const time = (t: Term): BindingTime => (t.kind === "var" ? "call" : t.kind === "param" ? "parameter" : "constant");

describe("occurrences", () => {
  it("counts a variable's occurrences, through syms", () => {
    const { system: s, dim } = system("[$add, h, [$mul, 2, s]]", "{s: [$add, h, h, w]}");
    expect(occurrences(s, dim, "h")).toBe(3);
    expect(occurrences(s, dim, "w")).toBe(1);
  });
});

describe("findWay", () => {
  it("goes down through the operators L1 inverts, and through syms", () => {
    const { system: s, dim } = system("[$add, [$neg, s], 2]", "{s: [$mul, [$sub, w, h], t]}");
    const way = findWay(s, dim, "h", time, "call");
    expect(way?.steps.map((x) => [x.node.op, x.index, x.node.at])).toEqual([
      ["$add", 0, "accepts.a[0]"],
      ["$neg", 0, "accepts.a[0].$add[0]"],
      ["$mul", 0, "let.s"],
      ["$sub", 1, "let.s.$mul[0]"],
    ]);
  });

  it("gives each node the binding time of the value it must take", () => {
    const { system: s, dim } = system("[$add, [$mul, [$sub, h, w], t], 2]");
    expect(findWay(s, dim, "h", time, "constant")?.steps.map((x) => x.time)).toEqual([
      "constant",
      "constant",
      "parameter",
    ]);
  });

  it("finds none through an operator L1 doesn't invert", () => {
    for (const dim of ["[$div, h, 2]", "[$add, [$abs, h], 1]", "[$pow, h, 2]", "[$if, [$gt, w, 0], h, 1]"]) {
      const { system: s, dim: d } = system(dim);
      expect(findWay(s, d, "h", time, "call"), dim).toBeUndefined();
    }
  });
});

describe("stepRequirements", () => {
  const op = (text: string) => system(text).dim as OpTerm;

  it("needs every other factor of a product nonzero", () => {
    const step = { node: op("[$mul, 2, h, t]"), index: 1 };
    expect(stepRequirements(step).map((r) => requirementAt(step, r))).toEqual([
      "accepts.a[0].$mul[0]",
      "accepts.a[0].$mul[2]",
    ]);
  });

  it("needs a divisor nonzero with the unknown in the numerator: the operator's own", () => {
    expect(stepRequirements({ node: op("[$ratio, h, t]"), index: 0 })).toEqual([{ kind: "divisor", index: 1 }]);
  });

  it("needs the numerator and the quotient nonzero with the unknown in the divisor", () => {
    const step = { node: op("[$ratio, t, h]"), index: 1 };
    expect(stepRequirements(step).map((r) => requirementAt(step, r))).toEqual([
      "accepts.a[0].$ratio[0]",
      "accepts.a[0]",
    ]);
  });

  it("needs nothing of a sum, a difference or a negation", () => {
    expect(stepRequirements({ node: op("[$add, h, t]"), index: 0 })).toEqual([]);
    expect(stepRequirements({ node: op("[$sub, t, h]"), index: 1 })).toEqual([]);
    expect(stepRequirements({ node: op("[$neg, h]"), index: 0 })).toEqual([]);
  });
});

describe("invertStep", () => {
  const r = (n: bigint, d = 1n) => Rat.of(n, d);

  it("inverts each operator for each argument", () => {
    expect(invertStep("$add", 1, r(10n), [r(3n), r(0n), r(4n)])?.toString()).toBe("3");
    expect(invertStep("$sub", 0, r(3n), [r(0n), r(4n)])?.toString()).toBe("7");
    expect(invertStep("$sub", 1, r(3n), [r(10n), r(0n)])?.toString()).toBe("7");
    expect(invertStep("$neg", 0, r(3n), [r(0n)])?.toString()).toBe("-3");
    expect(invertStep("$mul", 2, r(6n), [r(2n), r(4n), r(0n)])?.toString()).toBe("3/4");
    expect(invertStep("$ratio", 0, r(3n), [r(0n), r(4n)])?.toString()).toBe("12");
    expect(invertStep("$ratio", 1, r(3n), [r(6n), r(0n)])?.toString()).toBe("2");
  });

  it("has no value where a requirement fails", () => {
    expect(invertStep("$mul", 0, r(6n), [r(0n), r(0n)])).toBeUndefined();
    expect(invertStep("$ratio", 0, r(6n), [r(0n), r(0n)])).toBeUndefined();
    expect(invertStep("$ratio", 1, r(6n), [r(0n), r(0n)])).toBeUndefined();
    expect(invertStep("$ratio", 1, r(0n), [r(6n), r(0n)])).toBeUndefined();
  });

  it("gives a value that forward evaluation takes back to the value the operator must take", async () => {
    const arbStep = fc
      .tuple(
        fc.constantFrom<ArithOperator>("$add", "$sub", "$neg", "$mul", "$ratio"),
        fc.array(arbRat, { minLength: 3, maxLength: 3 }),
      )
      .chain(([op, args]) => {
        const arity = op === "$neg" ? 1 : op === "$sub" || op === "$ratio" ? 2 : 3;
        return fc.tuple(fc.constant(op), fc.constant(args.slice(0, arity)), fc.nat({ max: arity - 1 }), arbRat);
      });
    await fc.assert(
      fc.property(arbStep, ([op, args, index, v]) => {
        const x = invertStep(op, index, v, args);
        fc.pre(x !== undefined);
        const forward = applyOperator(
          op,
          args.map((a, j) => (j === index ? (x as Rat) : a)),
        );
        expect(forward?.toString()).toBe(v.toString());
      }),
      { seed: 7 },
    );
  });

  it("goes down through a fold's partial results, and agrees with forward evaluation, partials and all", async () => {
    // Small values, so that values meet, and ones near the bound, so that partials pass it.
    const big = Rat.of(BOUND);
    const value = fc.oneof(
      arbRat,
      fc.constantFrom(big, big.neg(), Rat.of(2n ** 30n), Rat.of(1n, 2n ** 30n), Rat.of(2n ** 52n)),
      fc.bigInt({ min: -BOUND, max: BOUND }).map((n) => Rat.of(n)),
    );
    const arbFold = fc
      .tuple(fc.constantFrom<"$add" | "$mul">("$add", "$mul"), fc.array(value, { minLength: 3, maxLength: 5 }), value)
      .chain(([op, args, v]) =>
        fc.tuple(fc.constant(op), fc.constant(args), fc.nat({ max: args.length - 1 }), fc.constant(v)),
      );
    await fc.assert(
      fc.property(arbFold, ([op, args, index, v]) => {
        const others = args.filter((_, j) => j !== index);
        fc.pre(op === "$add" || others.every((a) => !a.isZero()));
        // The exact value the argument must take, with no bound.
        const x = others.reduce((acc, a) => (op === "$add" ? acc.sub(a) : (acc.div(a) as Rat)), v);
        const r = invertBounded(op, index, v, args);
        const withX = args.map((a, j) => (j === index ? x : a));
        if (r.kind === "value") {
          expect(r.value.equals(x)).toBe(true);
          // Where the argument's own value is bounded, forward evaluation gives back v, every partial within.
          if (x.isBounded()) expect(apply(op, withX)).toEqual({ kind: "value", value: v });
        } else {
          expect(r.kind).toBe("bound");
          // A partial past the bound: forward evaluation passes the bound too, at a partial other than x itself.
          if (x.isBounded()) expect(apply(op, withX).kind).toBe("bound");
          if (r.kind === "bound") expect(r.reads.length).toBeGreaterThan(0);
        }
      }),
      { numRuns: 2000 },
    );
  });

  it("checks the partials between the top and the unknown, and those to its left, forward", () => {
    const big = Rat.of(BOUND);
    // spec/stages.md: when [$add, x, a, b] must be v, x + a is v − b; in [$add, a, b, x], a + b is checked first.
    expect(invertBounded("$add", 0, r(5n), [r(0n), big, big.neg()])).toEqual({ kind: "bound", reads: [0, 2] });
    expect(invertBounded("$add", 1, r(5n), [big.neg(), r(0n), big])).toEqual({ kind: "value", value: r(5n) });
    expect(invertBounded("$add", 2, r(5n), [big, big, r(0n)])).toEqual({ kind: "bound", reads: [0, 1] });
    expect(invertBounded("$mul", 0, r(6n), [r(0n), r(2n), r(0n)])).toEqual({ kind: "none" });
  });
});

describe("valuesDown", () => {
  it("gives the value each node on the way must take, the unknown's last", () => {
    const { system: s, dim } = system("[$add, [$mul, h, t], 2]");
    const way = findWay(s, dim, "h", time, "call");
    if (way === undefined) throw new Error("no way");
    const t4 = (t: Term) => (t.kind === "param" ? Rat.of(4n) : t.kind === "const" ? t.value : undefined);
    expect(valuesDown(way, Rat.of(14n), t4).map(String)).toEqual(["14", "12", "3"]);
    const t0 = (t: Term) => (t.kind === "param" ? Rat.ZERO : t.kind === "const" ? t.value : undefined);
    expect(valuesDown(way, Rat.of(14n), t0).map(String)).toEqual(["14", "12"]);
  });
});

describe("a division's term in an opened system", () => {
  /** The opened system of a case whose one accepted dim is `dim`, and that dim. */
  function opened(dim: string): { system: System; dim: Term } {
    const r = resolvedCase(`contract: {for_some: {h: {domain: int}, g: {domain: rat}}, accepts: {a: [${dim}]}}`);
    const o = openSystem(r.system);
    return { system: o, dim: o.accepts[0]?.dims[0] as Term };
  }

  it("is an occurrence of its quotient or its remainder, by key, and goes down to it", () => {
    const { system: s, dim } = opened("[$add, [$div, h, 4], [$mod, h, 4], 1]");
    const q = partKey("quotient", "accepts.a[0].$add[0]");
    expect(occurrences(s, dim, q)).toBe(1);
    expect(occurrences(s, dim, "h")).toBe(0);
    const way = findWay(s, dim, q, time, "call");
    expect(way?.steps.map((x) => [x.node.op, x.index])).toEqual([["$add", 0]]);
  });

  it("goes down through a $ceil to its quotient, negated", () => {
    const { system: s, dim } = opened("[$add, [$ceil, g], 1]");
    const q = partKey("quotient", "accepts.a[0].$add[0]");
    const way = findWay(s, dim, q, time, "call");
    expect(way?.steps.map((x) => [x.node.op, x.index])).toEqual([
      ["$add", 0],
      ["$ceil", 0],
    ]);
    if (way === undefined) throw new Error("no way");
    const leaf = (t: Term) => (t.kind === "const" ? t.value : undefined);
    expect(valuesDown(way, Rat.of(4n), leaf).map(String)).toEqual(["4", "3", "-3"]);
  });
});

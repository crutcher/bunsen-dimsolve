import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { openSystem } from "./divisions.js";
import { applyOperator } from "./evaluate.js";
import { findWay, invertStep, occurrences, requirementAt, stepRequirements, valuesDown } from "./invert.js";
import { Rat } from "./rational.js";
import { type ArithOperator, type BindingTime, type OpTerm, partKey, type System, type Term } from "./system.js";
import { arbRat } from "./testing/arbitraries.js";
import { resolvedCase } from "./testing/cases.js";

/** A system whose one accepted dim is `dim`, over variables h and w, a parameter t, and the syms given. */
function system(dim: string, lets = "{}"): { system: System; dim: Term } {
  const r = resolvedCase(
    `contract: {params: {t: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}}, let: ${lets}, accepts: {a: [${JSON.stringify(dim)}]}}\ninstances: {i: {t: 1}}`,
  );
  return { system: r.system, dim: r.system.accepts[0]?.dims[0] as Term };
}

const time = (t: Term): BindingTime => (t.kind === "var" ? "call" : t.kind === "param" ? "parameter" : "constant");

describe("occurrences", () => {
  it("counts a variable's occurrences, through syms", () => {
    const { system: s, dim } = system("(+ h (* 2 s))", "{s: (+ h h w)}");
    expect(occurrences(s, dim, "h")).toBe(3);
    expect(occurrences(s, dim, "w")).toBe(1);
  });
});

describe("findWay", () => {
  it("goes down through the operators L1 inverts, and through syms", () => {
    const { system: s, dim } = system("(+ (neg s) 2)", "{s: (* (- w h) t)}");
    const way = findWay(s, dim, "h", time, "call");
    expect(way?.steps.map((x) => [x.node.op, x.index, x.node.at])).toEqual([
      ["+", 0, "contract.accepts.a[0]"],
      ["neg", 0, "contract.accepts.a[0]/0"],
      ["*", 0, "contract.let.s"],
      ["-", 1, "contract.let.s/0"],
    ]);
  });

  it("gives each node the binding time of the value it must take", () => {
    const { system: s, dim } = system("(+ (* (- h w) t) 2)");
    expect(findWay(s, dim, "h", time, "constant")?.steps.map((x) => x.time)).toEqual([
      "constant",
      "constant",
      "parameter",
    ]);
  });

  it("finds none through an operator L1 doesn't invert", () => {
    for (const dim of ["(div h 2)", "(+ (abs h) 1)", "(^ h 2)", "(if (> w 0) h 1)"]) {
      const { system: s, dim: d } = system(dim);
      expect(findWay(s, d, "h", time, "call"), dim).toBeUndefined();
    }
  });
});

describe("stepRequirements", () => {
  const op = (text: string) => system(text).dim as OpTerm;

  it("needs every other factor of a product nonzero", () => {
    const step = { node: op("(* 2 h t)"), index: 1 };
    expect(stepRequirements(step).map((r) => requirementAt(step, r))).toEqual([
      "contract.accepts.a[0]/0",
      "contract.accepts.a[0]/2",
    ]);
  });

  it("needs a divisor nonzero with the unknown in the numerator: the operator's own", () => {
    expect(stepRequirements({ node: op("(/ h t)"), index: 0 })).toEqual([{ kind: "divisor", index: 1 }]);
  });

  it("needs the numerator and the quotient nonzero with the unknown in the divisor", () => {
    const step = { node: op("(/ t h)"), index: 1 };
    expect(stepRequirements(step).map((r) => requirementAt(step, r))).toEqual([
      "contract.accepts.a[0]/0",
      "contract.accepts.a[0]",
    ]);
  });

  it("needs nothing of a sum, a difference or a negation", () => {
    expect(stepRequirements({ node: op("(+ h t)"), index: 0 })).toEqual([]);
    expect(stepRequirements({ node: op("(- t h)"), index: 1 })).toEqual([]);
    expect(stepRequirements({ node: op("(neg h)"), index: 0 })).toEqual([]);
  });
});

describe("invertStep", () => {
  const r = (n: bigint, d = 1n) => Rat.of(n, d);

  it("inverts each operator for each argument", () => {
    expect(invertStep("+", 1, r(10n), [r(3n), r(0n), r(4n)])?.toString()).toBe("3");
    expect(invertStep("-", 0, r(3n), [r(0n), r(4n)])?.toString()).toBe("7");
    expect(invertStep("-", 1, r(3n), [r(10n), r(0n)])?.toString()).toBe("7");
    expect(invertStep("neg", 0, r(3n), [r(0n)])?.toString()).toBe("-3");
    expect(invertStep("*", 2, r(6n), [r(2n), r(4n), r(0n)])?.toString()).toBe("3/4");
    expect(invertStep("/", 0, r(3n), [r(0n), r(4n)])?.toString()).toBe("12");
    expect(invertStep("/", 1, r(3n), [r(6n), r(0n)])?.toString()).toBe("2");
  });

  it("has no value where a requirement fails", () => {
    expect(invertStep("*", 0, r(6n), [r(0n), r(0n)])).toBeUndefined();
    expect(invertStep("/", 0, r(6n), [r(0n), r(0n)])).toBeUndefined();
    expect(invertStep("/", 1, r(6n), [r(0n), r(0n)])).toBeUndefined();
    expect(invertStep("/", 1, r(0n), [r(6n), r(0n)])).toBeUndefined();
  });

  it("gives a value that forward evaluation takes back to the value the operator must take", async () => {
    const arbStep = fc
      .tuple(
        fc.constantFrom<ArithOperator>("+", "-", "neg", "*", "/"),
        fc.array(arbRat, { minLength: 3, maxLength: 3 }),
      )
      .chain(([op, args]) => {
        const arity = op === "neg" ? 1 : op === "-" || op === "/" ? 2 : 3;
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
});

describe("valuesDown", () => {
  it("gives the value each node on the way must take, the unknown's last", () => {
    const { system: s, dim } = system("(+ (* h t) 2)");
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
    const r = resolvedCase(
      `contract: {for_some: {h: {domain: int}, g: {domain: rat}}, accepts: {a: [${JSON.stringify(dim)}]}}`,
    );
    const o = openSystem(r.system);
    return { system: o, dim: o.accepts[0]?.dims[0] as Term };
  }

  it("is an occurrence of its quotient or its remainder, by key, and goes down to it", () => {
    const { system: s, dim } = opened("(+ (div h 4) (mod h 4) 1)");
    const q = partKey("quotient", "contract.accepts.a[0]/0");
    expect(occurrences(s, dim, q)).toBe(1);
    expect(occurrences(s, dim, "h")).toBe(0);
    const way = findWay(s, dim, q, time, "call");
    expect(way?.steps.map((x) => [x.node.op, x.index])).toEqual([["+", 0]]);
  });

  it("goes down through a ceil to its quotient, negated", () => {
    const { system: s, dim } = opened("(+ (ceil g) 1)");
    const q = partKey("quotient", "contract.accepts.a[0]/0");
    const way = findWay(s, dim, q, time, "call");
    expect(way?.steps.map((x) => [x.node.op, x.index])).toEqual([
      ["+", 0],
      ["ceil", 0],
    ]);
    if (way === undefined) throw new Error("no way");
    const leaf = (t: Term) => (t.kind === "const" ? t.value : undefined);
    expect(valuesDown(way, Rat.of(4n), leaf).map(String)).toEqual(["4", "3", "-3"]);
  });
});

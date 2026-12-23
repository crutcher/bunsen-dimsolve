import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { type Applied, apply, applyOperator } from "./evaluate.js";
import { BOUND, Rat } from "./rational.js";
import type { ArithOperator } from "./system.js";
import { arbRat } from "./testing/arbitraries.js";

/** Any bounded rational: small ones, so that values meet often, and ones of any size within the bound. */
const arbBounded: fc.Arbitrary<Rat> = fc.oneof(
  arbRat,
  fc.tuple(fc.bigInt({ min: -BOUND, max: BOUND }), fc.bigInt({ min: 1n, max: BOUND })).map(([n, d]) => Rat.of(n, d)),
  fc.bigInt({ min: -BOUND, max: BOUND }).map((n) => Rat.of(n)),
);

function show(a: Applied): string {
  return a.kind === "value" ? a.value.toString() : a.kind === "operand" ? `operand ${a.index}` : "bound";
}

/** The exact value, computed with no bound: the law's reference. */
function exact(op: ArithOperator, args: readonly Rat[]): Rat | undefined {
  const [a, b] = args as [Rat, Rat];
  switch (op) {
    case "+":
      return args.reduce((x, y) => x.add(y));
    case "*":
      return args.reduce((x, y) => x.mul(y));
    case "-":
      return a.sub(b);
    case "/":
      return a.div(b);
    case "^":
      return a.pow(b.num);
    default:
      return undefined;
  }
}

describe("apply", () => {
  it("gives the value, the operand that fails its requirement, or that the value is past the bound", () => {
    expect(show(apply("+", [Rat.of(3n), Rat.of(1n, 2n)]))).toBe("7/2");
    expect(show(apply("/", [Rat.ONE, Rat.ZERO]))).toBe("operand 1");
    expect(show(apply("^", [Rat.of(2n), Rat.of(1n, 2n)]))).toBe("operand 1");
    expect(show(apply("^", [Rat.ZERO, Rat.of(-1n)]))).toBe("operand 0");
    expect(show(apply("+", [Rat.of(BOUND), Rat.ONE]))).toBe("bound");
    expect(show(apply("-", [Rat.of(-BOUND), Rat.ONE]))).toBe("bound");
    expect(show(apply("/", [Rat.ONE, Rat.of(BOUND)]))).toBe(`1/${BOUND}`);
    expect(show(apply("*", [Rat.of(1n, BOUND), Rat.of(1n, 2n)]))).toBe("bound");
    expect(applyOperator("*", [Rat.of(BOUND), Rat.of(2n)])).toBeUndefined();
  });

  it("checks only the reduced result, not an operator's partial results", () => {
    const big = Rat.of(2n ** 30n);
    expect(show(apply("*", [big, big, Rat.of(1n, 2n ** 30n)]))).toBe(String(2n ** 30n));
    expect(show(apply("+", [Rat.of(BOUND), Rat.of(BOUND), Rat.of(-BOUND)]))).toBe(String(BOUND));
    expect(show(apply("*", [Rat.of(BOUND), Rat.of(1n, BOUND)]))).toBe("1");
  });

  it("decides a power from sizes before computing it", () => {
    const start = Date.now();
    expect(show(apply("^", [Rat.of(9n), Rat.of(387420489n)]))).toBe("bound");
    expect(show(apply("^", [Rat.of(1n, 2n), Rat.of(-BOUND)]))).toBe("bound");
    expect(show(apply("^", [Rat.of(-1n), Rat.of(BOUND)]))).toBe("-1");
    expect(show(apply("^", [Rat.of(-1n), Rat.of(-BOUND + 1n)]))).toBe("1");
    expect(show(apply("^", [Rat.ZERO, Rat.of(BOUND)]))).toBe("0");
    expect(show(apply("^", [Rat.ONE, Rat.of(-BOUND)]))).toBe("1");
    expect(show(apply("^", [Rat.of(2n), Rat.of(52n)]))).toBe(String(2n ** 52n));
    expect(show(apply("^", [Rat.of(2n), Rat.of(53n)]))).toBe("bound");
    expect(show(apply("^", [Rat.of(-2n), Rat.of(-52n)]))).toBe(`1/${2n ** 52n}`);
    expect(Date.now() - start).toBeLessThan(1000);
  });

  it("agrees with exact arithmetic within the bound, and is past the bound exactly where the exact value is", async () => {
    const arbCall = fc.oneof(
      fc
        .tuple(fc.constantFrom<ArithOperator>("+", "*"), fc.array(arbBounded, { minLength: 2, maxLength: 3 }))
        .map(([op, args]) => ({ op, args })),
      fc
        .tuple(fc.constantFrom<ArithOperator>("-", "/"), arbBounded, arbBounded)
        .map(([op, a, b]) => ({ op, args: [a, b] })),
      fc
        .tuple(arbBounded, fc.bigInt({ min: -70n, max: 70n }))
        .map(([a, k]) => ({ op: "^" as ArithOperator, args: [a, Rat.of(k)] })),
    );
    await fc.assert(
      fc.property(arbCall, ({ op, args }) => {
        const r = apply(op, args);
        if (r.kind === "operand") return;
        const want = exact(op, args);
        expect(want).toBeDefined();
        if (want === undefined) return;
        if (want.isBounded()) expect(r.kind === "value" && r.value.equals(want)).toBe(true);
        else expect(r.kind).toBe("bound");
      }),
      { numRuns: 2000 },
    );
  });
});

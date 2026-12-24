import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { type Applied, apply, applyOperator, boundedFold } from "./evaluate.js";
import { BOUND, EXPONENT_LIMIT, Rat } from "./rational.js";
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
    case "$add":
      return args.reduce((x, y) => x.add(y));
    case "$mul":
      return args.reduce((x, y) => x.mul(y));
    case "$sub":
      return a.sub(b);
    case "$ratio":
      return a.div(b);
    case "$pow":
      return a.pow(b.num);
    default:
      return undefined;
  }
}

describe("apply", () => {
  it("gives the value, the operand that fails its requirement, or that the value is past the bound", () => {
    expect(show(apply("$add", [Rat.of(3n), Rat.of(1n, 2n)]))).toBe("7/2");
    expect(show(apply("$ratio", [Rat.ONE, Rat.ZERO]))).toBe("operand 1");
    expect(show(apply("$pow", [Rat.of(2n), Rat.of(1n, 2n)]))).toBe("operand 1");
    expect(show(apply("$pow", [Rat.ZERO, Rat.of(-1n)]))).toBe("operand 0");
    expect(show(apply("$add", [Rat.of(BOUND), Rat.ONE]))).toBe("bound");
    expect(show(apply("$sub", [Rat.of(-BOUND), Rat.ONE]))).toBe("bound");
    expect(show(apply("$ratio", [Rat.ONE, Rat.of(BOUND)]))).toBe(`1/${BOUND}`);
    expect(show(apply("$mul", [Rat.of(1n, BOUND), Rat.of(1n, 2n)]))).toBe("bound");
    expect(applyOperator("$mul", [Rat.of(BOUND), Rat.of(2n)])).toBeUndefined();
  });

  it("takes a + or a * from the left, and checks each partial result, not an operation's own arithmetic", () => {
    // spec/stages.md, Values past the bound: [$mul, n, n, [$ratio, 1, n]] with n = 2³⁰ is past the bound, [$mul, [$ratio, 1, n], n, n] is not.
    const big = Rat.of(2n ** 30n);
    const inv = Rat.of(1n, 2n ** 30n);
    expect(apply("$mul", [big, big, inv])).toEqual({ kind: "bound", reads: 2 });
    expect(show(apply("$mul", [inv, big, big]))).toBe(String(2n ** 30n));
    expect(apply("$add", [Rat.of(BOUND), Rat.of(BOUND), Rat.of(-BOUND)])).toEqual({ kind: "bound", reads: 2 });
    expect(show(apply("$add", [Rat.of(BOUND), Rat.of(-BOUND), Rat.of(BOUND)]))).toBe(String(BOUND));
    expect(apply("$add", [Rat.ONE, Rat.ONE, Rat.of(BOUND)])).toEqual({ kind: "bound", reads: 3 });
    // A binary operation's own arithmetic is not a value: BOUND · 1/BOUND is 1.
    expect(show(apply("$mul", [Rat.of(BOUND), Rat.of(1n, BOUND)]))).toBe("1");
    expect(EXPONENT_LIMIT).toBe(52n);
  });

  it("gives a fold the value of the binary fold, past the bound exactly where some partial result is", async () => {
    await fc.assert(
      fc.property(
        fc.constantFrom<"$add" | "$mul">("$add", "$mul"),
        fc.array(arbBounded, { minLength: 2, maxLength: 5 }),
        (op, args) => {
          // The binary fold: [$add, a, b, c] as [$add, [$add, a, b], c], each node applied, and the first past the bound.
          let acc: Applied = { kind: "value", value: args[0] as Rat };
          let reads = 0;
          for (const [i, x] of args.entries()) {
            if (i === 0 || acc.kind !== "value") continue;
            acc = apply(op, [acc.value, x]);
            reads = i + 1;
          }
          const fold = boundedFold(op, args);
          expect(apply(op, args)).toEqual(fold);
          if (acc.kind === "value") expect(fold).toEqual(acc);
          else expect(fold).toEqual({ kind: "bound", reads });
          const partials = args.slice(1).map((_, i) => exact(op, args.slice(0, i + 2)) as Rat);
          expect(fold.kind === "bound").toBe(partials.some((p) => !p.isBounded()));
        },
      ),
      { numRuns: 2000 },
    );
  });

  it("decides a power from sizes before computing it", () => {
    const start = Date.now();
    expect(show(apply("$pow", [Rat.of(9n), Rat.of(387420489n)]))).toBe("bound");
    expect(show(apply("$pow", [Rat.of(1n, 2n), Rat.of(-BOUND)]))).toBe("bound");
    expect(show(apply("$pow", [Rat.of(-1n), Rat.of(BOUND)]))).toBe("-1");
    expect(show(apply("$pow", [Rat.of(-1n), Rat.of(-BOUND + 1n)]))).toBe("1");
    expect(show(apply("$pow", [Rat.ZERO, Rat.of(BOUND)]))).toBe("0");
    expect(show(apply("$pow", [Rat.ONE, Rat.of(-BOUND)]))).toBe("1");
    expect(show(apply("$pow", [Rat.of(2n), Rat.of(52n)]))).toBe(String(2n ** 52n));
    expect(show(apply("$pow", [Rat.of(2n), Rat.of(53n)]))).toBe("bound");
    expect(show(apply("$pow", [Rat.of(-2n), Rat.of(-52n)]))).toBe(`1/${2n ** 52n}`);
    expect(Date.now() - start).toBeLessThan(1000);
  });

  it("agrees with exact arithmetic within the bound, and is past the bound exactly where the exact value or a partial is", async () => {
    const arbCall = fc.oneof(
      fc
        .tuple(fc.constantFrom<ArithOperator>("$add", "$mul"), fc.array(arbBounded, { minLength: 2, maxLength: 3 }))
        .map(([op, args]) => ({ op, args })),
      fc
        .tuple(fc.constantFrom<ArithOperator>("$sub", "$ratio"), arbBounded, arbBounded)
        .map(([op, a, b]) => ({ op, args: [a, b] })),
      fc
        .tuple(arbBounded, fc.bigInt({ min: -70n, max: 70n }))
        .map(([a, k]) => ({ op: "$pow" as ArithOperator, args: [a, Rat.of(k)] })),
    );
    await fc.assert(
      fc.property(arbCall, ({ op, args }) => {
        const r = apply(op, args);
        if (r.kind === "operand") return;
        const want = exact(op, args);
        expect(want).toBeDefined();
        if (want === undefined) return;
        // A + or a * is past the bound where a partial result is, too (the fold law, below).
        const partial =
          (op === "$add" || op === "$mul") && args.length > 2 && !(exact(op, args.slice(0, 2)) as Rat).isBounded();
        if (want.isBounded() && !partial) expect(r.kind === "value" && r.value.equals(want)).toBe(true);
        else expect(r.kind).toBe("bound");
      }),
      { numRuns: 2000 },
    );
  });
});

describe("division", () => {
  it("gives a quotient and a remainder that recompose the dividend, the remainder in [0, c), floor and ceil by 1", async () => {
    const divisor = arbBounded.filter((c) => c.sign() > 0);
    await fc.assert(
      fc.property(arbBounded, divisor, (e, c) => {
        const q = apply("$div", [e, c]);
        const m = apply("$mod", [e, c]);
        // A divisor that is not a positive rational fails its requirement; here every one meets it.
        expect(q.kind).not.toBe("operand");
        expect(m.kind).not.toBe("operand");
        // The exact quotient and remainder, by the floor of e/c; each is past the bound exactly where its value is:
        // a remainder too, as [$mod, -16/3, 2⁵¹] has a numerator past it.
        const k = Rat.of((e.div(c) as Rat).floor());
        const r = e.sub(c.mul(k));
        expect(r.sign() >= 0 && r.compare(c) < 0).toBe(true);
        expect(c.mul(k).add(r).equals(e)).toBe(true);
        if (k.isBounded()) expect(q.kind === "value" && q.value.equals(k)).toBe(true);
        else expect(q.kind).toBe("bound");
        if (r.isBounded()) expect(m.kind === "value" && m.value.equals(r)).toBe(true);
        else expect(m.kind).toBe("bound");
        const floor = apply("$floor", [e]);
        const ceil = apply("$ceil", [e]);
        expect(floor.kind === "value" && floor.value.equals(Rat.of(e.floor()))).toBe(true);
        expect(ceil.kind === "value" && ceil.value.equals(Rat.of(-e.neg().floor()))).toBe(true);
        const frac = apply("$mod", [e, Rat.ONE]);
        expect(frac.kind === "value" && frac.value.equals(e.sub(Rat.of(e.floor())))).toBe(true);
      }),
      { numRuns: 2000 },
    );
  });

  it("fails a divisor that is not positive at the divisor", () => {
    for (const c of [Rat.ZERO, Rat.of(-2n)]) {
      expect(apply("$div", [Rat.ONE, c])).toEqual({ kind: "operand", index: 1 });
      expect(apply("$mod", [Rat.ONE, c])).toEqual({ kind: "operand", index: 1 });
    }
  });
});

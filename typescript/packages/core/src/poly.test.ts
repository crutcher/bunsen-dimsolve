import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { Poly, RatFunc } from "./poly.js";
import { Rat } from "./rational.js";
import { arbRat } from "./testing/arbitraries.js";

const k = Poly.symbol("k");
const n = Poly.symbol("n");
const c = (x: bigint, d = 1n) => Poly.constant(Rat.of(x, d));

/** Small polynomials in k and n. */
const arbPoly: fc.Arbitrary<Poly> = fc
  .array(fc.tuple(arbRat, fc.integer({ min: 0, max: 2 }), fc.integer({ min: 0, max: 2 })), { maxLength: 4 })
  .map((terms) => terms.reduce((p, [a, i, j]) => p.add(Poly.constant(a).mul(k.pow(i)).mul(n.pow(j))), Poly.ZERO));

const arbNonzero: fc.Arbitrary<Poly> = arbPoly.filter((p) => !p.isZero());

const arbRatFunc: fc.Arbitrary<RatFunc> = fc
  .tuple(arbPoly, arbPoly)
  .map(([a, b]) => RatFunc.of(a, b) ?? RatFunc.poly(a));

describe("Poly", () => {
  it("collects like terms, so that it is zero exactly when it has no terms", () => {
    expect(k.add(n).sub(n).sub(k).isZero()).toBe(true);
    expect(k.mul(n).sub(n.mul(k)).isZero()).toBe(true);
    expect(
      k
        .add(c(1n))
        .pow(2)
        .sub(k.mul(k))
        .sub(k.scale(Rat.of(2n)))
        .constant()
        ?.toString(),
    ).toBe("1");
    expect(k.constant()).toBeUndefined();
    expect(Poly.ZERO.constant()?.toString()).toBe("0");
  });

  it("finds the constant ratio of two polynomials, when there is one", () => {
    expect(k.mul(n).scale(Rat.of(-3n, 2n)).ratio(n.mul(k))?.toString()).toBe("-3/2");
    expect(k.add(n).ratio(k)).toBeUndefined();
    expect(k.ratio(Poly.ZERO)).toBeUndefined();
    expect(k.symbols()).toEqual(["k"]);
  });

  it("is a commutative ring", async () => {
    await fc.assert(
      fc.property(arbPoly, arbPoly, arbPoly, (a, b, x) => {
        expect(a.add(b).sub(b.add(a)).isZero()).toBe(true);
        expect(a.mul(b).sub(b.mul(a)).isZero()).toBe(true);
        expect(
          a
            .mul(b.add(x))
            .sub(a.mul(b).add(a.mul(x)))
            .isZero(),
        ).toBe(true);
        expect(
          a
            .mul(b)
            .mul(x)
            .sub(a.mul(b.mul(x)))
            .isZero(),
        ).toBe(true);
      }),
    );
  });
});

describe("Poly's division", () => {
  it("divides exactly, or not at all", () => {
    expect(k.mul(n).add(n).quotient(n)?.toString()).toBe("1 + 1*k");
    expect(k.add(n).pow(2).quotient(k.add(n))?.sub(k.add(n)).isZero()).toBe(true);
    expect(k.quotient(n)).toBeUndefined();
    expect(k.mul(k).add(c(1n)).quotient(k)).toBeUndefined();
    expect(k.quotient(Poly.ZERO)).toBeUndefined();
    expect(k.quotient(c(2n))?.toString()).toBe("1/2*k");
  });

  it("finds a greatest common divisor, with leading coefficient 1", () => {
    expect(Poly.gcd(k.mul(n).scale(Rat.of(2n)), n.mul(n)).toString()).toBe("1*n");
    expect(Poly.gcd(k, n).toString()).toBe("1");
    // (k + n)(k − n) and (k + n)²: k + n.
    const g = Poly.gcd(k.add(n).mul(k.sub(n)), k.add(n).pow(2));
    expect(g.ratio(k.add(n))).toBeDefined();
    expect(Poly.gcd(Poly.ZERO, k.scale(Rat.of(3n))).toString()).toBe("1*k");
    expect(Poly.gcd(Poly.ZERO, Poly.ZERO).isZero()).toBe(true);
  });

  it("evaluates, given each symbol's value", () => {
    expect(
      k
        .mul(n)
        .add(c(1n))
        .evaluate((x) => (x === "k" ? Rat.of(2n) : Rat.of(3n)))
        ?.toString(),
    ).toBe("7");
    expect(k.evaluate(() => undefined)).toBeUndefined();
  });

  it("undoes a product by its quotient", async () => {
    await fc.assert(
      fc.property(arbPoly, arbNonzero, (a, x) => {
        expect(a.mul(x).quotient(x)?.sub(a).isZero()).toBe(true);
      }),
    );
  });

  it("has a gcd that divides both, and that a common factor divides", async () => {
    await fc.assert(
      fc.property(arbNonzero, arbPoly, arbNonzero, (a, b, x) => {
        const g = Poly.gcd(a.mul(x), b.mul(x));
        expect(a.mul(x).quotient(g)).toBeDefined();
        expect(b.mul(x).quotient(g)).toBeDefined();
        expect(g.quotient(x)).toBeDefined();
      }),
    );
  });
});

describe("RatFunc", () => {
  const kf = RatFunc.symbol("k");
  const one = RatFunc.constant(Rat.ONE);

  it("is zero, or a constant, exactly, without reducing", () => {
    const f = kf.mul(kf).add(kf).div(kf.add(one)) as RatFunc; // (k² + k) / (k + 1) = k
    expect(f.sub(kf).isZero()).toBe(true);
    expect(f.constant()).toBeUndefined();
    expect((kf.add(one).div(kf.add(one).mul(RatFunc.constant(Rat.of(2n)))) as RatFunc).constant()?.toString()).toBe(
      "1/2",
    );
    expect(one.div(RatFunc.ZERO)).toBeUndefined();
    expect(kf.pow(-2)?.mul(kf.mul(kf)).constant()?.toString()).toBe("1");
    expect(RatFunc.ZERO.pow(-1)).toBeUndefined();
  });

  it("is a field: each nonzero value has an inverse, and the operations agree", async () => {
    await fc.assert(
      fc.property(arbRatFunc, arbRatFunc, (a, b) => {
        expect(a.add(b).sub(b).sub(a).isZero()).toBe(true);
        const q = a.div(b);
        if (b.isZero()) expect(q).toBeUndefined();
        else expect(q?.mul(b).sub(a).isZero()).toBe(true);
        if (!a.isZero()) expect((a.div(a) as RatFunc).constant()?.toString()).toBe("1");
      }),
    );
  });

  it("reduces to lowest terms, the same function", async () => {
    expect((kf.mul(RatFunc.symbol("n")).div(RatFunc.symbol("n")) as RatFunc).reduced().toString()).toBe("1*k");
    await fc.assert(
      fc.property(arbRatFunc, (f) => {
        const r = f.reduced();
        expect(r.sub(f).isZero()).toBe(true);
        expect(Poly.gcd(r.num, r.den).constant()).toBeDefined();
      }),
    );
  });
});

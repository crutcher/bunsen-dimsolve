import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { Rat } from "./rational.js";

/** Any rational, from small numerators and denominators, so that laws reach equal values often. */
export const arbRat: fc.Arbitrary<Rat> = fc
  .tuple(fc.bigInt({ min: -60n, max: 60n }), fc.bigInt({ min: 1n, max: 12n }))
  .map(([n, d]) => Rat.of(n, d));

describe("Rat", () => {
  it("reduces, with a positive denominator", () => {
    expect(Rat.of(6n, -4n).toString()).toBe("-3/2");
    expect(Rat.of(0n, -5n).toString()).toBe("0");
    expect(Rat.of(20n, 2n).toString()).toBe("10");
  });

  it("reads number atoms, and refuses other text", () => {
    expect(Rat.parse("6/4")?.toString()).toBe("3/2");
    expect(Rat.parse("-129/32")?.toString()).toBe("-129/32");
    expect(Rat.parse("-0")?.toString()).toBe("0");
    for (const bad of ["007", "1.5", "+3", "3/0", "3/04", "1e3", "", "-", "a"]) {
      expect(Rat.parse(bad)).toBeUndefined();
    }
  });

  it("divides exactly, with no value for a divisor of 0", () => {
    expect(Rat.of(3n).div(Rat.of(2n))?.toString()).toBe("3/2");
    expect(Rat.ONE.div(Rat.ZERO)).toBeUndefined();
  });

  it("floors toward negative infinity", () => {
    expect(Rat.of(-3n, 2n).floor()).toBe(-2n);
    expect(Rat.of(3n, 2n).floor()).toBe(1n);
    expect(Rat.of(-4n).floor()).toBe(-4n);
  });

  it("prints a value that reads back as itself", () => {
    fc.assert(fc.property(arbRat, (q) => Rat.parse(q.toString())?.equals(q) === true));
  });

  it("is a field: a - b + b = a, and (a / b) * b = a for b != 0", () => {
    fc.assert(
      fc.property(arbRat, arbRat, (a, b) => {
        expect(a.sub(b).add(b).equals(a)).toBe(true);
        const q = a.div(b);
        if (b.isZero()) expect(q).toBeUndefined();
        else expect(q?.mul(b).equals(a)).toBe(true);
      }),
    );
  });

  it("orders consistently with subtraction", () => {
    fc.assert(fc.property(arbRat, arbRat, (a, b) => Math.sign(a.compare(b)) === a.sub(b).sign()));
  });
});

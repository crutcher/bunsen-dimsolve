import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { Excluded, Membership } from "./membership.js";
import { Rat } from "./rational.js";
import { arbRat } from "./testing/arbitraries.js";

const r = (n: bigint, d = 1n) => Rat.of(n, d);

/** A strictly increasing, non-empty list of values. */
const arbValues: fc.Arbitrary<Rat[]> = fc
  .uniqueArray(arbRat, { minLength: 1, maxLength: 5, comparator: (a, b) => a.equals(b) })
  .map((vs) => vs.sort((a, b) => a.compare(b)));

const arbMembership: fc.Arbitrary<Membership> = fc
  .record({
    domain: fc.constantFrom("int" as const, "rat" as const),
    lower: fc.option(fc.record({ strict: fc.boolean(), value: arbRat }), { nil: undefined }),
    upper: fc.option(fc.record({ strict: fc.boolean(), value: arbRat }), { nil: undefined }),
    ne: fc.option(arbValues.map(Excluded.make), { nil: undefined }),
  })
  .map((p) => Membership.make(p));

describe("Excluded", () => {
  it("holds at least one value, in strictly increasing order", () => {
    expect(() => Excluded.make([])).toThrow(RangeError);
    expect(() => Excluded.make([r(3n), r(2n)])).toThrow(RangeError);
    expect(() => Excluded.make([r(2n), r(2n)])).toThrow(RangeError);
    expect(Excluded.make([r(-1n), r(1n, 2n)]).values).toEqual([r(-1n), r(1n, 2n)]);
  });

  it("writes one value as a number, several as a list", () => {
    expect(Excluded.make([r(0n)]).data()).toEqual(r(0n));
    expect(Excluded.make([r(2n), r(3n)]).data()).toEqual([r(2n), r(3n)]);
  });
});

describe("Membership", () => {
  const h = Membership.make({
    domain: "int",
    lower: { strict: false, value: r(1n) },
    ne: Excluded.make([r(2n), r(3n)]),
  });

  it("excludes each value of its ne", () => {
    expect([1n, 2n, 3n, 4n].map((v) => h.contains(r(v)))).toEqual([true, false, false, true]);
    expect(h.data()).toEqual({ domain: "int", ge: r(1n), ne: [r(2n), r(3n)] });
    expect(Membership.RAT_NE_0.data()).toEqual({ domain: "rat", ne: r(0n) });
  });

  it("lies within an ne only when it holds none of its values", () => {
    const geFour = Membership.make({ domain: "int", lower: { strict: false, value: r(4n) } });
    const notTwoThree = Membership.make({ domain: "int", ne: Excluded.make([r(2n), r(3n)]) });
    const notThree = Membership.make({ domain: "int", ne: Excluded.make([r(3n)]) });
    expect(geFour.within(notTwoThree)).toBe(true);
    expect(h.within(notTwoThree)).toBe(true);
    expect(h.within(notThree)).toBe(true);
    expect(notThree.within(notTwoThree)).toBe(false);
    expect(Membership.INT_GE_1.within(notTwoThree)).toBe(false);
  });

  it("is sound: a member of a membership within another is a member of the other", async () => {
    await fc.assert(
      fc.property(arbMembership, arbMembership, arbRat, (a, b, v) => {
        if (a.within(b) && a.contains(v)) expect(b.contains(v)).toBe(true);
      }),
    );
  });

  it("excludes exactly the values of its ne, of those its other keys hold", async () => {
    await fc.assert(
      fc.property(arbValues, arbRat, (vs, v) => {
        const m = Membership.make({ domain: "rat", ne: Excluded.make(vs) });
        expect(m.contains(v)).toBe(!vs.some((x) => x.equals(v)));
        expect(m.within(m)).toBe(true);
      }),
    );
  });

  it("has the requirements of L5's roots and logs, and the log's base requirement covers the base's own", () => {
    const r = (n: bigint, d = 1n) => Rat.of(n, d);
    expect([r(-2n), r(0n), r(3n)].map((v) => Membership.INT_NE_0.contains(v))).toEqual([true, false, true]);
    expect([r(-3n), r(0n), r(2n), r(5n)].map((v) => Membership.INT_ODD.contains(v))).toEqual([
      true,
      false,
      false,
      true,
    ]);
    expect([r(1n, 2n), r(1n), r(0n), r(-2n), r(3n)].map((v) => Membership.RAT_GT_0_NE_1.contains(v))).toEqual([
      true,
      false,
      false,
      false,
      true,
    ]);
    expect(Membership.INT_ODD.data()).toEqual({ domain: "int", mod: r(2n), rem: r(1n) });
    expect(Membership.RAT_GT_0_NE_1.within(Membership.RAT_NE_0)).toBe(true);
    expect(Membership.INT_NE_0.within(Membership.INT)).toBe(true);
    expect(Membership.INT_ODD.within(Membership.INT_NE_0)).toBe(true);
    expect(Membership.INT_NE_0.within(Membership.INT_ODD)).toBe(false);
  });
});

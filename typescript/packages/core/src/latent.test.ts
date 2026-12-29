import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import {
  type AffineTerm,
  affineExistence,
  GAP_LIMIT,
  intRange,
  productExistence,
  semigroupGaps,
  shareable,
} from "./latent.js";
import { Membership } from "./membership.js";
import { Rat } from "./rational.js";

const int = (lower?: [boolean, number], upper?: [boolean, number]) =>
  Membership.make({
    domain: "int",
    lower: lower === undefined ? undefined : { strict: lower[0], value: Rat.of(BigInt(lower[1])) },
    upper: upper === undefined ? undefined : { strict: upper[0], value: Rat.of(BigInt(upper[1])) },
  });
const GE1 = Membership.INT_GE_1;

describe("intRange", () => {
  it("gives the least and greatest integers of a membership with bounds alone", () => {
    expect(intRange(int([true, 0], [true, 5]))).toEqual({ least: 1n, greatest: 4n });
    expect(intRange(Membership.make({ domain: "int", lower: { strict: false, value: Rat.of(1n, 2n) } }))).toEqual({
      least: 1n,
      greatest: undefined,
    });
    expect(intRange(Membership.INT)).toEqual({ least: undefined, greatest: undefined });
  });

  it("is undefined for a rational, a residue or excluded values", () => {
    expect(intRange(Membership.RAT_GT_0)).toBeUndefined();
    expect(intRange(Membership.INT_ODD)).toBeUndefined();
    expect(intRange(Membership.INT_NE_0)).toBeUndefined();
  });
});

describe("productExistence (spec/levels.md, latent: sealed products)", () => {
  it("is every integer from 1 for integer factors from 1", () => {
    expect(productExistence([GE1, GE1])?.data()).toEqual({ domain: "int", ge: Rat.ONE });
  });

  it("reads memberships as written: {int, gt: 0} and {int, ge: 1/2} hold the same values, but aren't decided", () => {
    const half = Membership.make({ domain: "int", lower: { strict: false, value: Rat.of(1n, 2n) } });
    expect(productExistence([GE1, int([true, 0])])).toBeUndefined();
    expect(productExistence([GE1, half])).toBeUndefined();
    expect(productExistence([Membership.RAT_GT_0, int([true, 0])])).toBeUndefined();
    expect(shareable(int([true, 0]))).toBe(false);
  });

  it("is every positive rational when one factor is a positive rational", () => {
    expect(productExistence([Membership.RAT_GT_0, GE1])?.data()).toEqual({ domain: "rat", gt: Rat.ZERO });
  });

  it("isn't decided for a membership that sets more", () => {
    expect(productExistence([GE1, int([false, 1], [false, 4])])).toBeUndefined();
    expect(productExistence([GE1, Membership.INT])).toBeUndefined();
    expect(productExistence([GE1, int([false, 0])])).toBeUndefined();
  });

  it("shares only integer variables from 1", () => {
    expect(shareable(GE1)).toBe(true);
    expect(shareable(Membership.RAT_GT_0)).toBe(false);
  });
});

/** The positive integers no sum of the generators reaches, up to `top`, by brute force. */
function bruteGaps(gens: readonly number[], top: number): bigint[] {
  const reach = new Array<boolean>(top + 1).fill(false);
  reach[0] = true;
  for (let k = 1; k <= top; k++) reach[k] = gens.some((a) => k >= a && reach[k - a]);
  const out: bigint[] = [];
  for (let k = 1; k <= top; k++) if (!reach[k]) out.push(BigInt(k));
  return out;
}

function gcd(a: number, b: number): number {
  return b === 0 ? Math.abs(a) : gcd(b, a % b);
}

describe("semigroupGaps", () => {
  it("gives the spec's examples", () => {
    expect(semigroupGaps([3n, 5n], GAP_LIMIT)).toEqual([1n, 2n, 4n, 7n]);
    expect(semigroupGaps([2n, 3n], GAP_LIMIT)).toEqual([1n]);
    expect(semigroupGaps([1n, 9n], GAP_LIMIT)).toEqual([]);
    // 13h + 17w misses 96 values: more than the limit.
    expect(semigroupGaps([13n, 17n], GAP_LIMIT)).toBeUndefined();
    expect(semigroupGaps([13n, 17n], 96)?.length).toBe(96);
  });

  it("gives up at once when the least generator alone leaves more gaps than the limit", () => {
    expect(semigroupGaps([10n ** 30n, 10n ** 30n + 1n], GAP_LIMIT)).toBeUndefined();
  });

  it("refuses generators whose gcd isn't 1", () => {
    expect(() => semigroupGaps([2n, 4n], GAP_LIMIT)).toThrow(RangeError);
  });

  it("matches brute force, within the limit and past it", async () => {
    const gens = fc
      .array(fc.integer({ min: 1, max: 14 }), { minLength: 1, maxLength: 4 })
      .filter((g) => g.reduce(gcd) === 1);
    await fc.assert(
      fc.property(gens, fc.integer({ min: 0, max: 80 }), (g, limit) => {
        const max = Math.max(...g);
        const brute = bruteGaps(g, max * max + max);
        const got = semigroupGaps(
          g.map((a) => BigInt(a)),
          limit,
        );
        expect(got).toEqual(brute.length > limit ? undefined : brute);
      }),
      { numRuns: 3000 },
    );
  });
});

describe("affineExistence (spec/levels.md, latent: sealed affine nodes)", () => {
  it("gives the spec's examples", () => {
    // [$add, [$mul, 2, p], [$mul, 6, q], 1], p unbounded: every odd integer, whatever q's bounds.
    const mix = affineExistence(
      [
        { coefficient: 2n, membership: Membership.INT },
        { coefficient: 6n, membership: int([false, 1], [false, 3]) },
      ],
      1n,
    );
    expect(mix?.data()).toEqual({ domain: "int", mod: Rat.of(2n), rem: Rat.ONE });
    // 3h + 5w with h, w ≥ 1.
    const s = affineExistence(
      [
        { coefficient: 3n, membership: GE1 },
        { coefficient: 5n, membership: GE1 },
      ],
      0n,
    );
    expect(s?.data()).toEqual({ domain: "int", ge: Rat.of(8n), ne: [9n, 10n, 12n, 15n].map((k) => Rat.of(k)) });
    // 4p + 6q + 1, p ≥ 1, q > 0: one gap, written as a number.
    const semigroup = affineExistence(
      [
        { coefficient: 4n, membership: GE1 },
        { coefficient: 6n, membership: int([true, 0]) },
      ],
      1n,
    );
    expect(semigroup?.data()).toEqual({
      domain: "int",
      ge: Rat.of(11n),
      ne: Rat.of(13n),
      mod: Rat.of(2n),
      rem: Rat.ONE,
    });
  });

  it("isn't decided with an upper bound that binds, coefficients of both signs, too many gaps, or another key", () => {
    const le4 = int(undefined, [false, 4]);
    expect(
      affineExistence(
        [
          { coefficient: 1n, membership: GE1 },
          { coefficient: 1n, membership: le4 },
        ],
        0n,
      ),
    ).toBe(undefined);
    expect(
      affineExistence(
        [
          { coefficient: 1n, membership: GE1 },
          { coefficient: -1n, membership: GE1 },
        ],
        0n,
      ),
    ).toBe(undefined);
    expect(
      affineExistence(
        [
          { coefficient: 13n, membership: GE1 },
          { coefficient: 17n, membership: GE1 },
        ],
        0n,
      ),
    ).toBe(undefined);
    expect(
      affineExistence(
        [
          { coefficient: 1n, membership: GE1 },
          { coefficient: 1n, membership: Membership.INT_ODD },
        ],
        0n,
      ),
    ).toBe(undefined);
    // The unbounded variables' gcd, 2, doesn't divide 3.
    expect(
      affineExistence(
        [
          { coefficient: 2n, membership: Membership.INT },
          { coefficient: 3n, membership: GE1 },
        ],
        0n,
      ),
    ).toBe(undefined);
  });

  /** A bound of a generated membership: none, or inclusive or exclusive at a small integer. */
  const bound = fc.option(fc.tuple(fc.boolean(), fc.integer({ min: -3, max: 3 })), { nil: undefined });
  const term = fc.record({
    coefficient: fc.integer({ min: -4, max: 4 }).filter((c) => c !== 0),
    lower: bound,
    upper: fc.oneof({ arbitrary: fc.constant(undefined), weight: 3 }, bound),
  });

  it("holds exactly for the values the node reaches, brute-forced over a window", async () => {
    const W = 12;
    const R = 60;
    let decided = 0;
    await fc.assert(
      fc.property(fc.array(term, { minLength: 1, maxLength: 3 }), fc.integer({ min: -3, max: 3 }), (ts, b) => {
        const terms: AffineTerm[] = ts.map((t) => ({
          coefficient: BigInt(t.coefficient),
          membership: int(t.lower, t.upper),
        }));
        const m = affineExistence(terms, BigInt(b));
        if (m === undefined) return;
        decided++;
        // Every value Σ aᵢ·hᵢ + b, each hᵢ in its membership and in [-R, R]: enough to reach every value in [-W, W].
        const span = ts.reduce((n, t) => n + Math.abs(t.coefficient) * R, Math.abs(b));
        let reach = new Uint8Array(2 * span + 1);
        reach[b + span] = 1;
        for (const [i, t] of ts.entries()) {
          const next = new Uint8Array(2 * span + 1);
          const mem = terms[i]?.membership as Membership;
          const hs: number[] = [];
          for (let h = -R; h <= R; h++) if (mem.contains(Rat.of(BigInt(h)))) hs.push(h);
          for (let s = 0; s < reach.length; s++) {
            if (reach[s] === 0) continue;
            for (const h of hs) next[s + t.coefficient * h] = 1;
          }
          reach = next;
        }
        for (let v = -W; v <= W; v++) expect(m.contains(Rat.of(BigInt(v))), `${v}`).toBe(reach[v + span] === 1);
      }),
      { numRuns: 1500 },
    );
    expect(decided).toBeGreaterThan(100);
  });
});

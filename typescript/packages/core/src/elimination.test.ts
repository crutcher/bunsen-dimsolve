import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { basis, determinant, Echelon, inverse, multiply, type Row, rank, solve } from "./elimination.js";
import { RatFunc } from "./poly.js";
import { Rat } from "./rational.js";

const r = (x: number, d = 1) => Rat.of(BigInt(x), BigInt(d));
const k = RatFunc.symbol("k");
const n = RatFunc.symbol("n");
const one = RatFunc.constant(Rat.ONE);
const num = (x: number) => RatFunc.constant(r(x));

function rowOf(entries: Record<string, RatFunc | number>): Row {
  return new Map(Object.entries(entries).map(([v, c]) => [v, typeof c === "number" ? num(c) : c]));
}

const COLUMNS = ["h", "w", "z"] as const;

/** A coefficient: a small constant, or a small polynomial in k and n, so that rows over symbols are often dependent. */
const arbCoef: fc.Arbitrary<RatFunc> = fc.oneof(
  { arbitrary: fc.integer({ min: -2, max: 2 }).map(num), weight: 4 },
  { arbitrary: fc.constantFrom(k, n, k.add(one), k.mul(n), k.mul(k).sub(one), one.div(k) as RatFunc), weight: 2 },
);

const arbRow: fc.Arbitrary<Row> = fc
  .tuple(...COLUMNS.map(() => arbCoef))
  .map((cs) => new Map(cs.map((c, i) => [COLUMNS[i] as string, c])));

/** Rows, some of them combinations of others, so that rank is often below the count. */
const arbRows: fc.Arbitrary<Row[]> = fc
  .tuple(fc.array(arbRow, { minLength: 1, maxLength: 3 }), fc.array(fc.tuple(arbCoef, arbCoef), { maxLength: 2 }))
  .map(([rows, combos]) => [
    ...rows,
    ...combos.map(([a, b]) => {
      const x = rows[0] as Row;
      const y = rows[rows.length - 1] as Row;
      return new Map(COLUMNS.map((v) => [v as string, (x.get(v) as RatFunc).mul(a).add((y.get(v) as RatFunc).mul(b))]));
    }),
  ]);

describe("rank and the first basis", () => {
  it("is exact over the coefficients as symbols, not structural", () => {
    // conformance/l2/rank.yaml: the second row is twice the first.
    expect(rank([rowOf({ h: 1, w: 1, z: 1 }), rowOf({ h: 2, w: 2, z: 2 }), rowOf({ h: 1, w: -1 })])).toBe(2);
    expect(rank([rowOf({ h: 1, w: k }), rowOf({ h: k, w: k.mul(k) })])).toBe(1);
    expect(rank([rowOf({ h: 1, w: k }), rowOf({ h: 1, w: -1 })])).toBe(2);
    expect(rank([rowOf({ h: 0 }), rowOf({})])).toBe(0);
  });

  it("keeps each row, in the order given, that raises the rank of those kept before it", () => {
    // examples/blocks.yaml: a₀ and a₁ in h and w; a₂ adds no rank.
    expect(basis([rowOf({ h: 1, w: k }), rowOf({ h: 1, w: -1 }), rowOf({ h: 1, w: 1 }), rowOf({ n: 1 })])).toEqual([
      0, 1, 3,
    ]);
    expect(basis([rowOf({ h: 1, w: 1 }), rowOf({ h: 1, w: 1 }), rowOf({ h: 1, w: -1 })])).toEqual([0, 2]);
    const e = new Echelon();
    expect(e.add(rowOf({ h: k, w: 1 }))).toBe(true);
    expect(e.reduce(rowOf({ h: k.mul(n), w: n })).size).toBe(0);
  });

  it("does not depend on the order of the rows given to it", async () => {
    await fc.assert(
      fc.property(
        arbRows.chain((rows) => fc.tuple(fc.constant(rows), fc.shuffledSubarray(rows, { minLength: rows.length }))),
        ([rows, shuffled]) => {
          const n0 = rank(rows);
          expect(rank(shuffled)).toBe(n0);
          expect(basis(shuffled).length).toBe(n0);
          // A first basis is independent: its rank is its size.
          const kept = basis(rows).map((i) => rows[i] as Row);
          expect(rank(kept)).toBe(kept.length);
        },
      ),
      { numRuns: 300 },
    );
  });
});

describe("determinant", () => {
  it("is zero exactly when the matrix is singular for every value of its symbols", () => {
    expect(
      determinant([
        [one, k],
        [one, num(-1)],
      ])
        .sub(num(-1).sub(k))
        .isZero(),
    ).toBe(true);
    expect(
      determinant([
        [one, k],
        [k, k.mul(k)],
      ]).isZero(),
    ).toBe(true);
    expect(
      determinant([
        [one.div(k) as RatFunc, num(0)],
        [n, k],
      ])
        .constant()
        ?.toString(),
    ).toBe("1");
    expect(
      determinant([
        [num(0), one],
        [one, num(0)],
      ])
        .constant()
        ?.toString(),
    ).toBe("-1");
  });

  it("is zero exactly when the rank of a square matrix is below its size", async () => {
    await fc.assert(
      fc.property(arbRows, (rows) => {
        const square = rows.slice(0, COLUMNS.length);
        fc.pre(square.length === COLUMNS.length);
        const m = square.map((row) => COLUMNS.map((v) => row.get(v) as RatFunc));
        expect(determinant(m).isZero()).toBe(rank(square) < COLUMNS.length);
      }),
      { numRuns: 300 },
    );
  });
});

describe("solve", () => {
  it("solves by exact elimination, or finds the matrix singular", () => {
    expect(
      solve(
        [
          [r(1), r(2)],
          [r(1), r(-1)],
        ],
        [r(6), r(3)],
      )?.map(String),
    ).toEqual(["4", "1"]);
    expect(
      solve(
        [
          [r(1), r(2)],
          [r(1), r(-1)],
        ],
        [r(7), r(3)],
      )?.map(String),
    ).toEqual(["13/3", "4/3"]);
    expect(
      solve(
        [
          [r(0), r(1)],
          [r(1), r(0)],
        ],
        [r(2), r(3)],
      )?.map(String),
    ).toEqual(["3", "2"]);
    expect(
      solve(
        [
          [r(1), r(1)],
          [r(2), r(2)],
        ],
        [r(1), r(2)],
      ),
    ).toBeUndefined();
    expect(solve([], [])).toEqual([]);
  });

  it("agrees with substitution: its values satisfy each equation, and it finds a solution exactly when nonsingular", async () => {
    const small = fc.integer({ min: -3, max: 3 }).map((x) => r(x));
    await fc.assert(
      fc.property(
        fc
          .integer({ min: 1, max: 4 })
          .chain((size) =>
            fc.tuple(
              fc.array(fc.array(small, { minLength: size, maxLength: size }), { minLength: size, maxLength: size }),
              fc.array(small, { minLength: size, maxLength: size }),
            ),
          ),
        ([a, b]) => {
          const x = solve(a, b);
          const det = determinant(a.map((row) => row.map((c) => RatFunc.constant(c))));
          expect(x === undefined).toBe(det.isZero());
          if (x === undefined) return;
          a.forEach((row, i) => {
            const lhs = row.reduce((acc, c, j) => acc.add(c.mul(x[j] as Rat)), Rat.ZERO);
            expect(lhs.equals(b[i] as Rat)).toBe(true);
          });
        },
      ),
      { numRuns: 1000 },
    );
  });
});

describe("inverse", () => {
  it("inverts a nonsingular matrix, and finds a singular one", () => {
    const inv = inverse([
      [r(1), r(2)],
      [r(1), r(-1)],
    ]);
    expect(inv?.map((row) => row.map(String))).toEqual([
      ["1/3", "2/3"],
      ["1/3", "-1/3"],
    ]);
    expect(multiply(inv ?? [], [r(6), r(3)]).map(String)).toEqual(["4", "1"]);
    expect(
      inverse([
        [r(1), r(1)],
        [r(2), r(2)],
      ]),
    ).toBeUndefined();
  });

  it("gives, multiplied by a right side, what solve gives, and exists exactly when solve finds a solution", async () => {
    const small = fc.oneof(
      fc.integer({ min: -3, max: 3 }).map((x) => r(x)),
      fc.constantFrom(r(1, 2), r(-2, 3)),
    );
    await fc.assert(
      fc.property(
        fc
          .integer({ min: 1, max: 4 })
          .chain((size) =>
            fc.tuple(
              fc.array(fc.array(small, { minLength: size, maxLength: size }), { minLength: size, maxLength: size }),
              fc.array(small, { minLength: size, maxLength: size }),
            ),
          ),
        ([a, b]) => {
          const inv = inverse(a);
          const x = solve(a, b);
          expect(inv === undefined).toBe(x === undefined);
          if (inv === undefined || x === undefined) return;
          expect(multiply(inv, b).map(String)).toEqual(x.map(String));
        },
      ),
      { numRuns: 1000 },
    );
  });
});

/**
 * Exact elimination (spec/levels.md, L2): the rank of affine equations over their coefficients as symbols, the first
 * basis, a block's determinant, and the solve of a block on values.
 *
 * Determine decides rank over rational functions (poly.ts), never by guessing values: {@link Echelon} keeps the rows
 * seen so far in reduced form, and a row **raises the rank** when it does not reduce to zero against them. The
 * **first basis** of rows in a given order ({@link basis}) keeps each that raises the rank of those kept before it.
 * {@link determinant} decides whether a block is nonsingular for every value of its symbols. Instantiate and invoke
 * solve a block on values by Gaussian elimination over the rationals ({@link solve}), or, where a strategy factors it
 * once, by its {@link inverse}, which each call {@link multiply | multiplies} by its right side; their intermediate
 * values are steps of one operation, not values of the system, so only the solution meets the bound.
 *
 * @module
 */
import { compareText } from "./path.js";
import { RatFunc } from "./poly.js";
import { Rat } from "./rational.js";

/** A row of coefficients: each column, by name, with its coefficient; a column it doesn't hold is zero. */
export type Row = ReadonlyMap<string, RatFunc>;

/** The columns a row holds with a coefficient that is not zero, sorted. */
function support(row: Row): string[] {
  return [...row]
    .filter(([, c]) => !c.isZero())
    .map(([v]) => v)
    .sort(compareText);
}

/**
 * Rows in reduced echelon form over rational functions: each kept row has a pivot column, its coefficient 1 there,
 * and no other kept row has a coefficient there that is not zero.
 *
 * @example
 * ```ts
 * const e = new Echelon();
 * const one = RatFunc.constant(Rat.ONE);
 * e.add(new Map([["h", one], ["w", one]])); // true
 * e.add(new Map([["h", one.add(one)], ["w", one.add(one)]])); // false: twice the first
 * e.rank; // 1
 * ```
 */
export class Echelon {
  private readonly rows: { pivot: string; row: Map<string, RatFunc> }[] = [];

  /** The number of rows kept: the rank of every row added. */
  get rank(): number {
    return this.rows.length;
  }

  /** A row less its components along the kept rows: zero exactly when it adds no rank. */
  reduce(row: Row): Map<string, RatFunc> {
    const r = new Map(row);
    for (const { pivot, row: p } of this.rows) {
      const c = r.get(pivot);
      if (c === undefined || c.isZero()) continue;
      for (const [v, x] of p) {
        const next = (r.get(v) ?? RatFunc.ZERO).sub(c.mul(x));
        if (next.isZero()) r.delete(v);
        else r.set(v, next);
      }
    }
    for (const [v, x] of r) if (x.isZero()) r.delete(v);
    return r;
  }

  /** Adds a row when it raises the rank, and says whether it did. */
  add(row: Row): boolean {
    const r = this.reduce(row);
    const pivot = support(r)[0];
    if (pivot === undefined) return false;
    const inverse = RatFunc.constant(Rat.ONE).div(r.get(pivot) as RatFunc) as RatFunc;
    const normal = new Map([...r].map(([v, x]) => [v, x.mul(inverse)]));
    for (const k of this.rows) {
      const c = k.row.get(pivot);
      if (c === undefined) continue;
      for (const [v, x] of normal) {
        const next = (k.row.get(v) ?? RatFunc.ZERO).sub(c.mul(x));
        if (next.isZero()) k.row.delete(v);
        else k.row.set(v, next);
      }
    }
    this.rows.push({ pivot, row: normal });
    return true;
  }
}

/**
 * The rank of rows over their coefficients as symbols.
 *
 * @example
 * ```ts
 * rank([rowOf({ h: 1, w: 1, z: 1 }), rowOf({ h: 2, w: 2, z: 2 }), rowOf({ h: 1, w: -1 })]); // 2
 * ```
 */
export function rank(rows: readonly Row[]): number {
  const e = new Echelon();
  for (const r of rows) e.add(r);
  return e.rank;
}

/**
 * The first basis of rows, in the order given: the indices of those that raise the rank of the rows kept before
 * them.
 *
 * @example
 * ```ts
 * basis([rowOf({ h: 1, w: 1 }), rowOf({ h: 1, w: 1 }), rowOf({ h: 1, w: -1 })]); // [0, 2]
 * ```
 */
export function basis(rows: readonly Row[]): number[] {
  const e = new Echelon();
  return rows.flatMap((r, i) => (e.add(r) ? [i] : []));
}

/**
 * The determinant of a square matrix of rational functions, by elimination: zero exactly when the matrix is
 * singular for every value of its symbols.
 *
 * @example
 * ```ts
 * // [[1, k], [1, -1]]: −1 − k.
 * determinant([[one, k], [one, one.neg()]]).toString(); // "-1 + -1*k"
 * ```
 */
export function determinant(matrix: readonly (readonly RatFunc[])[]): RatFunc {
  const m = matrix.map((r) => [...r]);
  const n = m.length;
  let det = RatFunc.constant(Rat.ONE);
  for (let col = 0; col < n; col++) {
    const p = m.findIndex((r, i) => i >= col && !(r[col] as RatFunc).isZero());
    if (p < 0) return RatFunc.ZERO;
    if (p !== col) {
      [m[p], m[col]] = [m[col] as RatFunc[], m[p] as RatFunc[]];
      det = det.neg();
    }
    const pivotRow = m[col] as RatFunc[];
    const pivot = pivotRow[col] as RatFunc;
    det = det.mul(pivot);
    for (let i = col + 1; i < n; i++) {
      const row = m[i] as RatFunc[];
      const f = (row[col] as RatFunc).div(pivot) as RatFunc;
      if (f.isZero()) continue;
      for (let j = col; j < n; j++) row[j] = (row[j] as RatFunc).sub(f.mul(pivotRow[j] as RatFunc));
    }
  }
  return det;
}

/**
 * Solves `a · x = b` for a square matrix of rationals, by Gaussian elimination with the first nonzero pivot in
 * each column: the solution, or `undefined` when the matrix is singular.
 *
 * @example
 * ```ts
 * // h + 2w = 6, h − w = 3: h = 4, w = 1.
 * solve([[r(1), r(2)], [r(1), r(-1)]], [r(6), r(3)])?.map(String); // ["4", "1"]
 * solve([[r(1), r(1)], [r(2), r(2)]], [r(1), r(2)]); // undefined
 * ```
 */
export function solve(a: readonly (readonly Rat[])[], b: readonly Rat[]): Rat[] | undefined {
  const n = a.length;
  const m = a.map((r, i) => [...r, b[i] as Rat]);
  for (let col = 0; col < n; col++) {
    const p = m.findIndex((r, i) => i >= col && !(r[col] as Rat).isZero());
    if (p < 0) return undefined;
    [m[p], m[col]] = [m[col] as Rat[], m[p] as Rat[]];
    const pivotRow = m[col] as Rat[];
    const pivot = pivotRow[col] as Rat;
    for (let i = 0; i < n; i++) {
      if (i === col) continue;
      const row = m[i] as Rat[];
      const f = (row[col] as Rat).div(pivot) as Rat;
      if (f.isZero()) continue;
      for (let j = col; j <= n; j++) row[j] = (row[j] as Rat).sub(f.mul(pivotRow[j] as Rat));
    }
  }
  return m.map((r, i) => (r[n] as Rat).div(r[i] as Rat) as Rat);
}

/**
 * The inverse of a square matrix of rationals, by Gauss–Jordan elimination with the first nonzero pivot in each
 * column, or `undefined` when the matrix is singular. A block factored once (strategy.ts) keeps it, and each call
 * multiplies it by the call's right side, which gives the solution {@link solve} gives: a nonsingular system has one.
 *
 * @example
 * ```ts
 * // [[1, 2], [1, −1]]⁻¹ = [[1/3, 2/3], [1/3, −1/3]].
 * inverse([[r(1), r(2)], [r(1), r(-1)]])?.map((row) => row.map(String)); // [["1/3", "2/3"], ["1/3", "-1/3"]]
 * inverse([[r(1), r(1)], [r(2), r(2)]]); // undefined
 * ```
 */
export function inverse(a: readonly (readonly Rat[])[]): Rat[][] | undefined {
  const n = a.length;
  const m = a.map((r, i) => [...r, ...Array.from({ length: n }, (_, j) => (i === j ? Rat.ONE : Rat.ZERO))]);
  for (let col = 0; col < n; col++) {
    const p = m.findIndex((r, i) => i >= col && !(r[col] as Rat).isZero());
    if (p < 0) return undefined;
    [m[p], m[col]] = [m[col] as Rat[], m[p] as Rat[]];
    const pivotRow = m[col] as Rat[];
    const scale = Rat.ONE.div(pivotRow[col] as Rat) as Rat;
    for (let j = 0; j < 2 * n; j++) pivotRow[j] = (pivotRow[j] as Rat).mul(scale);
    for (let i = 0; i < n; i++) {
      if (i === col) continue;
      const row = m[i] as Rat[];
      const f = row[col] as Rat;
      if (f.isZero()) continue;
      for (let j = 0; j < 2 * n; j++) row[j] = (row[j] as Rat).sub(f.mul(pivotRow[j] as Rat));
    }
  }
  return m.map((r) => r.slice(n));
}

/**
 * The product of a square matrix and a vector: what a factored block's inverse gives for a right side.
 *
 * @example
 * ```ts
 * // [[1/3, 2/3], [1/3, −1/3]] · [6, 3] = [4, 1].
 * multiply([[r(1, 3), r(2, 3)], [r(1, 3), r(-1, 3)]], [r(6), r(3)]).map(String); // ["4", "1"]
 * ```
 */
export function multiply(m: readonly (readonly Rat[])[], v: readonly Rat[]): Rat[] {
  return m.map((row) => row.reduce((acc, x, j) => acc.add(x.mul(v[j] as Rat)), Rat.ZERO));
}

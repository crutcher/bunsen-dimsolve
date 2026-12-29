/**
 * The existence conditions of the `latent` extension (spec/levels.md, `latent`): the values a sealed node can take,
 * as a membership at its path, given its internal variables' memberships.
 *
 * Determine (determine.ts) seals nodes over internal variables that the rounds leave unbound, and asks this module
 * what each one requires:
 *
 * - a **sealed product**, the product of internal variables, each once, requires {@link productExistence}: every
 *   integer at or above 1 when each variable is `{domain: int, ge: 1}`, or every positive rational when each is that
 *   or `{domain: rat, gt: 0}`, and one at least is the second;
 * - a **sealed affine node**, `a₁·h₁ + … + aₙ·hₙ + b` with constant integers, requires {@link affineExistence}: where
 *   some variables are unbounded and the gcd of their coefficients divides every coefficient, a residue class;
 *   where every coefficient is positive and every variable has a lower bound and no upper one, the values from the
 *   least, `m₀`, in steps of the coefficients' gcd, less the **gaps** of the numerical semigroup the reduced
 *   coefficients generate ({@link semigroupGaps}), when there are at most {@link GAP_LIMIT}.
 *
 * Anything else is not decided here, and the contract is beyond profile. A product's memberships are read as
 * written: `{domain: int, gt: 0}` is not `{domain: int, ge: 1}`, though the two hold the same values. An affine
 * node's bounds are read by the least integer they hold.
 *
 * @module
 */
import { Excluded, Membership } from "./membership.js";
import { Rat } from "./rational.js";

/** The most gaps a sealed affine node's existence condition lists: one with more isn't decided. */
export const GAP_LIMIT = 64;

/** The integer range of a membership that is `{domain: int}` with at most a lower and an upper bound. */
export interface IntRange {
  /** The least integer it holds, or `undefined` with no lower bound. */
  readonly least: bigint | undefined;
  /** The greatest integer it holds, or `undefined` with no upper bound. */
  readonly greatest: bigint | undefined;
}

function ceil(r: Rat): bigint {
  return -r.neg().floor();
}

/**
 * The integer range of a membership that is `{domain: int}` with at most a lower bound, `ge` or `gt`, and an upper
 * bound, `le` or `lt`, and nothing else; `undefined` for any other.
 *
 * @example
 * ```ts
 * intRange(Membership.INT_GE_1); // { least: 1n, greatest: undefined }
 * intRange(Membership.RAT_GT_0); // undefined
 * ```
 */
export function intRange(m: Membership): IntRange | undefined {
  if (m.domain !== "int" || m.ne !== undefined || m.residue !== undefined) return undefined;
  const lower = m.lower;
  const upper = m.upper;
  const least = lower === undefined ? undefined : lower.strict ? lower.value.floor() + 1n : ceil(lower.value);
  const greatest = upper === undefined ? undefined : upper.strict ? ceil(upper.value) - 1n : upper.value.floor();
  return { least, greatest };
}

/** Whether a membership is `{domain: int, ge: 1}` as written: an inclusive lower bound of 1, and nothing else. */
function isIntGe1(m: Membership): boolean {
  return (
    m.domain === "int" &&
    m.lower?.strict === false &&
    m.lower.value.equals(Rat.ONE) &&
    m.upper === undefined &&
    m.ne === undefined &&
    m.residue === undefined
  );
}

/** Whether a membership is exactly `{domain: rat, gt: 0}`. */
function isRatGt0(m: Membership): boolean {
  return (
    m.domain === "rat" &&
    m.lower?.strict === true &&
    m.lower.value.isZero() &&
    m.upper === undefined &&
    m.ne === undefined &&
    m.residue === undefined
  );
}

/**
 * Whether a variable of a sealed product may be shared with another sealed product: its membership is
 * `{domain: int, ge: 1}`, as written (spec/levels.md, `latent`).
 *
 * @example
 * ```ts
 * shareable(Membership.INT_GE_1); // true
 * shareable(Membership.RAT_GT_0); // false: the nodes' values would be tied
 * ```
 */
export function shareable(m: Membership): boolean {
  return isIntGe1(m);
}

/**
 * The existence condition of a sealed product, from its variables' memberships, as written: `{domain: int, ge: 1}`
 * when each is that; `{domain: rat, gt: 0}` when each is that or `{domain: rat, gt: 0}`, and one at least is the second; or
 * `undefined`, not decided, for any other.
 *
 * @example
 * ```ts
 * productExistence([Membership.INT_GE_1, Membership.INT_GE_1])?.data(); // { domain: "int", ge: 1 }
 * productExistence([Membership.RAT_GT_0, Membership.INT_GE_1])?.data(); // { domain: "rat", gt: 0 }
 * productExistence([Membership.INT, Membership.INT_GE_1]); // undefined
 * ```
 */
export function productExistence(memberships: readonly Membership[]): Membership | undefined {
  if (memberships.every(isIntGe1)) return Membership.INT_GE_1;
  if (memberships.every((m) => isIntGe1(m) || isRatGt0(m))) return Membership.RAT_GT_0;
  return undefined;
}

function gcd(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) [x, y] = [y, x % y];
  return x;
}

function floorMod(a: bigint, m: bigint): bigint {
  const r = a % m;
  return r < 0n ? r + m : r;
}

/**
 * The gaps of the numerical semigroup that positive integers generate: the positive integers that are no sum of the
 * generators, each taken any number of times, in increasing order; or `undefined` when they are more than `limit`.
 * The generators' gcd must be 1, so that the gaps are finitely many.
 *
 * Computed from the Apéry set of the least generator `m`: the least sum in each residue class modulo `m`. Every
 * number in a class below its least sum is a gap, and none above it is. When `m − 1` exceeds the limit, the gaps
 * `1 … m − 1` alone do.
 *
 * @example
 * ```ts
 * semigroupGaps([3n, 5n], 64); // [1n, 2n, 4n, 7n]
 * semigroupGaps([13n, 17n], 64); // undefined: 96 gaps
 * semigroupGaps([1n, 7n], 64); // []
 * ```
 */
export function semigroupGaps(generators: readonly bigint[], limit: number): bigint[] | undefined {
  if (generators.length === 0 || generators.some((a) => a < 1n)) throw new RangeError("generators are positive");
  if (generators.reduce(gcd, 0n) !== 1n) throw new RangeError("the generators' gcd is 1");
  let m = generators[0] as bigint;
  for (const a of generators) if (a < m) m = a;
  if (m - 1n > BigInt(limit)) return undefined;
  const size = Number(m);
  // Dijkstra over the residues modulo m: the least sum in each class.
  const least: (bigint | undefined)[] = Array.from({ length: size }, (_, r) => (r === 0 ? 0n : undefined));
  const done = new Array<boolean>(size).fill(false);
  for (;;) {
    let r = -1;
    for (let i = 0; i < size; i++) {
      const v = least[i];
      if (done[i] || v === undefined) continue;
      if (r < 0 || v < (least[r] as bigint)) r = i;
    }
    if (r < 0) break;
    done[r] = true;
    const base = least[r] as bigint;
    for (const a of generators) {
      const s = base + a;
      const j = Number(floorMod(s, m));
      const known = least[j];
      if (known === undefined || s < known) least[j] = s;
    }
  }
  let count = 0n;
  for (const [r, w] of least.entries()) count += ((w as bigint) - BigInt(r)) / m;
  if (count > BigInt(limit)) return undefined;
  const out: bigint[] = [];
  for (const [r, w] of least.entries()) for (let k = BigInt(r); k < (w as bigint); k += m) if (k > 0n) out.push(k);
  return out.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}

/** A variable of a sealed affine node: its coefficient, a nonzero integer, and its membership. */
export interface AffineTerm {
  /** Its coefficient. */
  readonly coefficient: bigint;
  /** Its membership. */
  readonly membership: Membership;
}

/**
 * The existence condition of a sealed affine node, `a₁·h₁ + … + aₙ·hₙ + b`, from its variables' coefficients and
 * memberships and its constant `b` (spec/levels.md, `latent`), or `undefined` when it isn't decided:
 *
 * - **the bounds can't bind:** some variables have neither bound, and the gcd `g` of their coefficients divides
 *   every coefficient: `{domain: int}`, with `mod: g, rem: b mod g` when `g > 1`;
 * - **lower bounds bind:** every coefficient is positive, and every variable has a lower bound and no upper bound:
 *   `{domain: int, ge: m₀}`, with `m₀ = b + Σ aᵢ·lᵢ` and `lᵢ` the least integer of each membership, with
 *   `mod: g, rem: m₀ mod g` when the coefficients' gcd `g > 1`, and with `ne` holding `m₀ + g·k` for each gap `k` of the
 *   semigroup the numbers `aᵢ / g` generate, when there are any and no more than {@link GAP_LIMIT}.
 *
 * Each membership must be `{domain: int}` with at most a lower and an upper bound. Any other node, one with an upper
 * bound that binds or coefficients of both signs among them, or a variable whose range holds no integer, is not
 * decided.
 *
 * @example
 * ```ts
 * const ge1 = Membership.INT_GE_1;
 * affineExistence([{ coefficient: 3n, membership: ge1 }, { coefficient: 5n, membership: ge1 }], 0n)?.data();
 * // { domain: "int", ge: 8, ne: [9, 10, 12, 15] }
 * affineExistence([{ coefficient: 2n, membership: Membership.INT }, { coefficient: 6n, membership: ge1 }], 1n)?.data();
 * // { domain: "int", mod: 2, rem: 1 }
 * ```
 */
export function affineExistence(terms: readonly AffineTerm[], constant: bigint): Membership | undefined {
  if (terms.length === 0 || terms.some((t) => t.coefficient === 0n)) return undefined;
  const ranges: IntRange[] = [];
  for (const t of terms) {
    const r = intRange(t.membership);
    if (r === undefined) return undefined;
    if (r.least !== undefined && r.greatest !== undefined && r.least > r.greatest) return undefined;
    ranges.push(r);
  }
  const free = terms.filter((_, i) => ranges[i]?.least === undefined && ranges[i]?.greatest === undefined);
  if (free.length > 0) {
    const g = free.map((t) => t.coefficient).reduce(gcd, 0n);
    if (!terms.every((t) => t.coefficient % g === 0n)) return undefined;
    return g > 1n
      ? Membership.make({ domain: "int", residue: { mod: g, rem: floorMod(constant, g) } })
      : Membership.INT;
  }
  if (
    !terms.every((t, i) => t.coefficient > 0n && ranges[i]?.least !== undefined && ranges[i]?.greatest === undefined)
  ) {
    return undefined;
  }
  const m0 = terms.reduce((acc, t, i) => acc + t.coefficient * (ranges[i]?.least as bigint), constant);
  const g = terms.map((t) => t.coefficient).reduce(gcd, 0n);
  const gaps = semigroupGaps(
    terms.map((t) => t.coefficient / g),
    GAP_LIMIT,
  );
  if (gaps === undefined) return undefined;
  return Membership.make({
    domain: "int",
    lower: { strict: false, value: Rat.of(m0) },
    ...(g > 1n ? { residue: { mod: g, rem: floorMod(m0, g) } } : {}),
    ...(gaps.length > 0 ? { ne: Excluded.make(gaps.map((k) => Rat.of(m0 + g * k))) } : {}),
  });
}

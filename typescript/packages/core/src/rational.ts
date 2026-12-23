/**
 * Exact rationals on `bigint`: dimsolve's only value domain (spec/format.md, Numbers).
 *
 * A {@link Rat} is always reduced, with a positive denominator, so two equal values have the same fields. The
 * invariant is kept by the one private constructor: every value is made by {@link Rat.of}, which reduces. There
 * is no floating point anywhere, and no fixed width: a value is as large as it needs to be.
 *
 * @module
 */

function gcd(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) {
    [x, y] = [y, x % y];
  }
  return x;
}

/** The number-atom grammar of spec/format.md: `'-'? natural ('/' positive)?`. */
const NUMBER_ATOM = /^(-?)(0|[1-9][0-9]*)(?:\/([1-9][0-9]*))?$/;

/**
 * An exact rational number, reduced, with a positive denominator.
 *
 * @example
 * ```ts
 * const half = Rat.of(6n, 4n).sub(Rat.ONE); // 1/2
 * half.toString(); // "1/2"
 * Rat.parse("-129/32")?.isInteger(); // false
 * ```
 */
export class Rat {
  /** The numerator, with the value's sign. */
  readonly num: bigint;
  /** The denominator: always positive, and coprime with the numerator. */
  readonly den: bigint;

  private constructor(num: bigint, den: bigint) {
    this.num = num;
    this.den = den;
  }

  /** Zero. */
  static readonly ZERO: Rat = new Rat(0n, 1n);
  /** One. */
  static readonly ONE: Rat = new Rat(1n, 1n);

  /**
   * The rational `num / den`, reduced. Throws a `RangeError` when `den` is 0: callers that may divide by zero
   * use {@link Rat.div}, which gives `undefined` instead.
   *
   * @example
   * ```ts
   * Rat.of(6n, -4n).toString(); // "-3/2"
   * ```
   */
  static of(num: bigint, den = 1n): Rat {
    if (den === 0n) throw new RangeError("a rational's denominator is never 0");
    const sign = den < 0n ? -1n : 1n;
    const g = gcd(num, den);
    const n = (sign * num) / (g === 0n ? 1n : g);
    const d = (sign * den) / (g === 0n ? 1n : g);
    return new Rat(n, d);
  }

  /**
   * Reads a number atom (spec/format.md, Numbers): `0`, `12`, `-3`, `6/4`. Gives `undefined` for any other
   * text, such as `007`, `1.5`, `+3` or `3/0`.
   *
   * @example
   * ```ts
   * Rat.parse("6/4")?.toString(); // "3/2"
   * Rat.parse("007"); // undefined
   * ```
   */
  static parse(text: string): Rat | undefined {
    const m = NUMBER_ATOM.exec(text);
    if (!m) return undefined;
    const n = BigInt(m[2] ?? "0");
    const d = m[3] === undefined ? 1n : BigInt(m[3]);
    return Rat.of(m[1] === "-" ? -n : n, d);
  }

  /** Whether `text` is a number atom. */
  static isAtom(text: string): boolean {
    return NUMBER_ATOM.test(text);
  }

  /** Whether the value is an integer. */
  isInteger(): boolean {
    return this.den === 1n;
  }

  /** Whether the value is 0. */
  isZero(): boolean {
    return this.num === 0n;
  }

  /** The sign: -1, 0 or 1. */
  sign(): -1 | 0 | 1 {
    return this.num < 0n ? -1 : this.num > 0n ? 1 : 0;
  }

  /** The sum. */
  add(o: Rat): Rat {
    return Rat.of(this.num * o.den + o.num * this.den, this.den * o.den);
  }

  /** The difference. */
  sub(o: Rat): Rat {
    return Rat.of(this.num * o.den - o.num * this.den, this.den * o.den);
  }

  /** The product. */
  mul(o: Rat): Rat {
    return Rat.of(this.num * o.num, this.den * o.den);
  }

  /** The exact quotient, or `undefined` when `o` is 0. */
  div(o: Rat): Rat | undefined {
    if (o.num === 0n) return undefined;
    return Rat.of(this.num * o.den, this.den * o.num);
  }

  /** The negation. */
  neg(): Rat {
    return new Rat(-this.num, this.den);
  }

  /** The absolute value. */
  abs(): Rat {
    return this.num < 0n ? this.neg() : this;
  }

  /** The greatest integer at or below the value. */
  floor(): bigint {
    const q = this.num / this.den;
    return this.num < 0n && q * this.den !== this.num ? q - 1n : q;
  }

  /**
   * The integer power `this^e`, or `undefined` when `e` is negative and the value is 0.
   *
   * @example
   * ```ts
   * Rat.of(2n).pow(-2n)?.toString(); // "1/4"
   * ```
   */
  pow(e: bigint): Rat | undefined {
    if (e < 0n) {
      if (this.num === 0n) return undefined;
      return Rat.of(this.den ** -e, this.num ** -e);
    }
    return Rat.of(this.num ** e, this.den ** e);
  }

  /** Compares two values: negative, zero or positive, as `this` is less than, equal to or greater than `o`. */
  compare(o: Rat): number {
    const d = this.num * o.den - o.num * this.den;
    return d < 0n ? -1 : d > 0n ? 1 : 0;
  }

  /** Whether the two values are equal. */
  equals(o: Rat): boolean {
    return this.num === o.num && this.den === o.den;
  }

  /** The value as a reduced number atom: `3/2`, `-4`, `0`. */
  toString(): string {
    return this.den === 1n ? this.num.toString() : `${this.num}/${this.den}`;
  }
}

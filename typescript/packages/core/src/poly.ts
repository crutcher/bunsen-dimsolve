/**
 * Polynomials and rational functions over the rationals, in named symbols: the coefficients of affine equations
 * as symbols (spec/levels.md, L2: Rank).
 *
 * At L2, the rank of a set of affine equations is taken over the values their coefficients read, treated as
 * symbols: each coefficient is a rational function of the parameters and the bound variables it reads, and the rank
 * is exact, by polynomial arithmetic. No values are guessed. A {@link Poly} is a polynomial with {@link Rat}
 * coefficients, in canonical form, so that it is zero exactly when it has no terms. A {@link RatFunc} is a quotient
 * of two polynomials, the denominator never zero. It is not kept reduced: whether it is zero, or a constant, is
 * decided exactly without a greatest common divisor ({@link RatFunc.isZero}, {@link RatFunc.constant}), and
 * {@link RatFunc.reduced} gives its lowest terms, where the symbols its numerator reads matter.
 *
 * A symbol is any string: affine.ts names a parameter or a variable by its name, and any other value it can't
 * take apart by the term's printed form.
 *
 * @module
 */
import { compareText } from "./path.js";
import { Rat } from "./rational.js";

/** A monomial: each symbol with its exponent, at least 1, sorted by symbol. The empty monomial is 1. */
export type Monomial = readonly (readonly [string, number])[];

/** A term of a polynomial: a nonzero coefficient on a monomial. */
interface PolyTerm {
  readonly mono: Monomial;
  readonly coef: Rat;
}

/** The key of a monomial: symbols are printed names or terms, which never hold the control characters used here. */
function monoKey(m: Monomial): string {
  return m.map(([s, e]) => `${s}\u0001${e}`).join("\u0000");
}

function monoMul(a: Monomial, b: Monomial): Monomial {
  const exps = new Map<string, number>(a);
  for (const [s, e] of b) exps.set(s, (exps.get(s) ?? 0) + e);
  return [...exps].sort(([x], [y]) => compareText(x, y));
}

/**
 * A polynomial with rational coefficients, in named symbols, in canonical form: like terms collected, and no term
 * with a zero coefficient.
 *
 * @example
 * ```ts
 * const k = Poly.symbol("k");
 * const p = k.add(Poly.constant(Rat.ONE)).mul(k.sub(Poly.constant(Rat.ONE))); // k² − 1
 * p.sub(k.mul(k)).constant()?.toString(); // "-1"
 * p.isZero(); // false
 * ```
 */
export class Poly {
  private readonly terms: ReadonlyMap<string, PolyTerm>;

  private constructor(terms: ReadonlyMap<string, PolyTerm>) {
    this.terms = terms;
  }

  /** The zero polynomial. */
  static readonly ZERO: Poly = new Poly(new Map());

  /** The constant polynomial `c`. */
  static constant(c: Rat): Poly {
    return c.isZero() ? Poly.ZERO : new Poly(new Map([["", { mono: [], coef: c }]]));
  }

  /** The polynomial that is one symbol. */
  static symbol(name: string): Poly {
    const mono: Monomial = [[name, 1]];
    return new Poly(new Map([[monoKey(mono), { mono, coef: Rat.ONE }]]));
  }

  private static collect(terms: Iterable<PolyTerm>): Poly {
    const out = new Map<string, PolyTerm>();
    for (const t of terms) {
      const key = monoKey(t.mono);
      const known = out.get(key);
      const coef = known === undefined ? t.coef : known.coef.add(t.coef);
      if (coef.isZero()) out.delete(key);
      else out.set(key, { mono: t.mono, coef });
    }
    return new Poly(out);
  }

  /** Whether the polynomial is zero. */
  isZero(): boolean {
    return this.terms.size === 0;
  }

  /** The polynomial's value when it is a constant, 0 included; `undefined` when it reads a symbol. */
  constant(): Rat | undefined {
    if (this.terms.size === 0) return Rat.ZERO;
    const t = this.terms.get("");
    return this.terms.size === 1 && t !== undefined ? t.coef : undefined;
  }

  /** The symbols the polynomial reads, sorted. */
  symbols(): string[] {
    const out = new Set<string>();
    for (const t of this.terms.values()) for (const [s] of t.mono) out.add(s);
    return [...out].sort(compareText);
  }

  /** The coefficient on a monomial, given by its key; 0 when the polynomial has no such term. */
  private coefficient(key: string): Rat {
    return this.terms.get(key)?.coef ?? Rat.ZERO;
  }

  /** The key of the greatest monomial, by code point, of a nonzero polynomial: any fixed order serves. */
  private leadingKey(): string | undefined {
    let best: string | undefined;
    for (const k of this.terms.keys()) if (best === undefined || compareText(k, best) > 0) best = k;
    return best;
  }

  /** The sum. */
  add(o: Poly): Poly {
    return Poly.collect([...this.terms.values(), ...o.terms.values()]);
  }

  /** The negation. */
  neg(): Poly {
    return this.scale(Rat.ONE.neg());
  }

  /** The difference. */
  sub(o: Poly): Poly {
    return this.add(o.neg());
  }

  /** The product with a constant. */
  scale(c: Rat): Poly {
    if (c.isZero()) return Poly.ZERO;
    return new Poly(new Map([...this.terms].map(([k, t]) => [k, { mono: t.mono, coef: t.coef.mul(c) }])));
  }

  /** The product. */
  mul(o: Poly): Poly {
    const out: PolyTerm[] = [];
    for (const a of this.terms.values()) {
      for (const b of o.terms.values()) out.push({ mono: monoMul(a.mono, b.mono), coef: a.coef.mul(b.coef) });
    }
    return Poly.collect(out);
  }

  /** The power with a natural exponent, by repeated squaring. */
  pow(e: number): Poly {
    let result = Poly.constant(Rat.ONE);
    let base: Poly = this;
    for (let k = e; k > 0; k >>= 1) {
      if (k & 1) result = result.mul(base);
      if (k > 1) base = base.mul(base);
    }
    return result;
  }

  /**
   * The constant `c` with `this = c · o`, when there is one, for a nonzero `o`; `undefined` otherwise. Decided
   * exactly: two polynomials that are multiples by a constant have the same monomials, so `c` is the ratio of their
   * coefficients on `o`'s leading monomial, and then `this − c · o` must be zero.
   *
   * @example
   * ```ts
   * const k = Poly.symbol("k");
   * k.scale(Rat.of(3n)).ratio(k)?.toString(); // "3"
   * k.add(Poly.constant(Rat.ONE)).ratio(k); // undefined
   * ```
   */
  ratio(o: Poly): Rat | undefined {
    const lead = o.leadingKey();
    if (lead === undefined) return undefined;
    const c = this.coefficient(lead).div(o.coefficient(lead));
    if (c === undefined) return undefined;
    return this.sub(o.scale(c)).isZero() ? c : undefined;
  }

  /** The greatest exponent of a symbol in the polynomial; 0 when it doesn't read it. */
  degreeIn(s: string): number {
    let d = 0;
    for (const t of this.terms.values()) for (const [x, e] of t.mono) if (x === s && e > d) d = e;
    return d;
  }

  /** The polynomial as one in `s`: each exponent of `s` that occurs, with its coefficient, which doesn't read `s`. */
  coefficientsIn(s: string): Map<number, Poly> {
    const parts = new Map<number, PolyTerm[]>();
    for (const t of this.terms.values()) {
      const e = t.mono.find(([x]) => x === s)?.[1] ?? 0;
      const rest = { mono: t.mono.filter(([x]) => x !== s), coef: t.coef };
      parts.set(e, [...(parts.get(e) ?? []), rest]);
    }
    return new Map([...parts].map(([e, ts]) => [e, Poly.collect(ts)]));
  }

  /** The coefficient of the greatest power of `s`. */
  private leadingIn(s: string): Poly {
    return this.coefficientsIn(s).get(this.degreeIn(s)) ?? Poly.ZERO;
  }

  /**
   * The exact quotient `this / o`, when `o` divides the polynomial; `undefined` otherwise, and when `o` is zero.
   * Long division in one symbol of `o`, its leading coefficients divided in turn by the same rule.
   *
   * @example
   * ```ts
   * const [k, n] = [Poly.symbol("k"), Poly.symbol("n")];
   * k.mul(n).add(n).quotient(n)?.toString(); // "1 + 1*k"
   * k.quotient(n); // undefined
   * ```
   */
  quotient(o: Poly): Poly | undefined {
    const c = o.constant();
    if (c !== undefined) {
      const r = Rat.ONE.div(c);
      return r === undefined ? undefined : this.scale(r);
    }
    const x = o.symbols()[0] as string;
    const d = o.degreeIn(x);
    const lead = o.leadingIn(x);
    let rest: Poly = this;
    let q = Poly.ZERO;
    while (!rest.isZero()) {
      const dr = rest.degreeIn(x);
      if (dr < d) return undefined;
      const t = rest.leadingIn(x).quotient(lead);
      if (t === undefined) return undefined;
      const step = t.mul(Poly.symbol(x).pow(dr - d));
      q = q.add(step);
      rest = rest.sub(step.mul(o));
    }
    return q;
  }

  /**
   * A greatest common divisor, scaled so that its greatest monomial by code point has coefficient 1; 0 only when
   * both are 0. Taken one symbol at a time: the gcd of the contents, which don't read the symbol, times the primitive
   * part of the last nonzero pseudo-remainder of the primitive parts.
   *
   * @example
   * ```ts
   * const [k, n] = [Poly.symbol("k"), Poly.symbol("n")];
   * Poly.gcd(k.mul(n).scale(Rat.of(2n)), n.mul(n)).toString(); // "1*n"
   * Poly.gcd(k, n).toString(); // "1"
   * ```
   */
  static gcd(a: Poly, b: Poly): Poly {
    if (a.isZero()) return b.monic();
    if (b.isZero()) return a.monic();
    if (a.constant() !== undefined || b.constant() !== undefined) return Poly.constant(Rat.ONE);
    const x = [...a.symbols(), ...b.symbols()].sort(compareText)[0] as string;
    const ca = a.contentIn(x);
    const cb = b.contentIn(x);
    let p = a.quotient(ca) as Poly;
    let q = b.quotient(cb) as Poly;
    while (!q.isZero()) {
      const r = p.pseudoRemainder(q, x);
      p = q;
      q = r.isZero() ? r : (r.quotient(r.contentIn(x)) as Poly);
    }
    const g = p.degreeIn(x) === 0 ? Poly.constant(Rat.ONE) : p;
    return Poly.gcd(ca, cb).mul(g).monic();
  }

  /** The gcd of the coefficients in `s`: a polynomial that doesn't read `s`. */
  private contentIn(s: string): Poly {
    let g = Poly.ZERO;
    for (const c of this.coefficientsIn(s).values()) g = Poly.gcd(g, c);
    return g;
  }

  /** The pseudo-remainder of division by `o` in `s`, for an `o` that reads `s`. */
  private pseudoRemainder(o: Poly, s: string): Poly {
    const d = o.degreeIn(s);
    const lead = o.leadingIn(s);
    let r: Poly = this;
    while (!r.isZero() && r.degreeIn(s) >= d) {
      const step = r.leadingIn(s).mul(Poly.symbol(s).pow(r.degreeIn(s) - d));
      r = r.mul(lead).sub(step.mul(o));
    }
    return r;
  }

  /** The polynomial scaled so that its greatest monomial by code point has coefficient 1; 0 stays 0. */
  private monic(): Poly {
    const lead = this.leadingKey();
    return lead === undefined ? this : this.scale(Rat.ONE.div(this.coefficient(lead)) as Rat);
  }

  /**
   * Its value, given each symbol's; `undefined` when a symbol it reads has none.
   *
   * @example
   * ```ts
   * Poly.symbol("k").add(Poly.constant(Rat.ONE)).evaluate(() => Rat.of(2n))?.toString(); // "3"
   * ```
   */
  evaluate(value: (s: string) => Rat | undefined): Rat | undefined {
    let sum = Rat.ZERO;
    for (const t of this.terms.values()) {
      let product = t.coef;
      for (const [s, e] of t.mono) {
        const v = value(s);
        if (v === undefined) return undefined;
        product = product.mul(v.pow(BigInt(e)) as Rat);
      }
      sum = sum.add(product);
    }
    return sum;
  }

  /** The polynomial as text, terms by monomial: for tests and messages. */
  toString(): string {
    if (this.terms.size === 0) return "0";
    return [...this.terms.entries()]
      .sort(([a], [b]) => compareText(a, b))
      .map(([, t]) => [t.coef.toString(), ...t.mono.map(([s, e]) => (e === 1 ? s : `${s}^${e}`))].join("*"))
      .join(" + ");
  }
}

/**
 * A rational function: a quotient of two polynomials, its denominator never zero. It is not kept in lowest terms
 * ({@link RatFunc.reduced}); a denominator that is a constant is divided into the numerator, so that a polynomial is always
 * over 1.
 *
 * @example
 * ```ts
 * const d = RatFunc.symbol("d");
 * const c = RatFunc.constant(Rat.ONE).add(RatFunc.constant(Rat.ONE).div(d) as RatFunc); // 1 + 1/d
 * c.isZero(); // false
 * c.constant(); // undefined: it reads d
 * c.sub(c).constant()?.toString(); // "0"
 * ```
 */
export class RatFunc {
  /** The numerator. */
  readonly num: Poly;
  /** The denominator: never zero. */
  readonly den: Poly;

  private constructor(num: Poly, den: Poly) {
    this.num = num;
    this.den = den;
  }

  /** The quotient `num / den`, or `undefined` when `den` is zero. */
  static of(num: Poly, den: Poly): RatFunc | undefined {
    if (den.isZero()) return undefined;
    if (num.isZero()) return RatFunc.ZERO;
    const c = den.constant();
    if (c !== undefined) return new RatFunc(num.scale(Rat.ONE.div(c) as Rat), Poly.constant(Rat.ONE));
    return new RatFunc(num, den);
  }

  /** Zero. */
  static readonly ZERO: RatFunc = new RatFunc(Poly.ZERO, Poly.constant(Rat.ONE));

  /** The constant `c`. */
  static constant(c: Rat): RatFunc {
    return new RatFunc(Poly.constant(c), Poly.constant(Rat.ONE));
  }

  /** The rational function that is one symbol. */
  static symbol(name: string): RatFunc {
    return new RatFunc(Poly.symbol(name), Poly.constant(Rat.ONE));
  }

  /** A polynomial, over 1. */
  static poly(p: Poly): RatFunc {
    return new RatFunc(p, Poly.constant(Rat.ONE));
  }

  /** Whether it is zero: whether its numerator is. */
  isZero(): boolean {
    return this.num.isZero();
  }

  /**
   * Its value when it is a constant, 0 included, whatever values its symbols take; `undefined` otherwise. Exact:
   * `num / den` is the constant `c` exactly when `num = c · den`.
   *
   * @example
   * ```ts
   * const k = RatFunc.symbol("k");
   * (k.mul(k).div(k.mul(k)) as RatFunc).constant()?.toString(); // "1"
   * ```
   */
  constant(): Rat | undefined {
    if (this.num.isZero()) return Rat.ZERO;
    return this.num.ratio(this.den);
  }

  /**
   * The same rational function in lowest terms: its numerator and its denominator divided by their gcd.
   *
   * @example
   * ```ts
   * const [k, n] = [RatFunc.symbol("k"), RatFunc.symbol("n")];
   * (k.mul(n).div(n) as RatFunc).reduced().toString(); // "1*k"
   * ```
   */
  reduced(): RatFunc {
    const g = Poly.gcd(this.num, this.den);
    return RatFunc.of(this.num.quotient(g) as Poly, this.den.quotient(g) as Poly) as RatFunc;
  }

  /** The symbols its numerator and its denominator read, sorted. */
  symbols(): string[] {
    return [...new Set([...this.num.symbols(), ...this.den.symbols()])].sort(compareText);
  }

  /** The sum. */
  add(o: RatFunc): RatFunc {
    if (o.isZero()) return this;
    if (this.isZero()) return o;
    return RatFunc.of(this.num.mul(o.den).add(o.num.mul(this.den)), this.den.mul(o.den)) as RatFunc;
  }

  /** The negation. */
  neg(): RatFunc {
    return new RatFunc(this.num.neg(), this.den);
  }

  /** The difference. */
  sub(o: RatFunc): RatFunc {
    return this.add(o.neg());
  }

  /** The product. */
  mul(o: RatFunc): RatFunc {
    if (this.isZero() || o.isZero()) return RatFunc.ZERO;
    return RatFunc.of(this.num.mul(o.num), this.den.mul(o.den)) as RatFunc;
  }

  /** The quotient, or `undefined` when `o` is zero. */
  div(o: RatFunc): RatFunc | undefined {
    return RatFunc.of(this.num.mul(o.den), this.den.mul(o.num));
  }

  /** The power with an integer exponent, or `undefined` when it is negative and the base is zero. */
  pow(e: number): RatFunc | undefined {
    if (e < 0) return RatFunc.of(this.den.pow(-e), this.num.pow(-e));
    return RatFunc.of(this.num.pow(e), this.den.pow(e));
  }

  /** As text: for tests and messages. */
  toString(): string {
    const d = this.den.constant();
    return d?.equals(Rat.ONE) ? this.num.toString() : `(${this.num}) / (${this.den})`;
  }
}

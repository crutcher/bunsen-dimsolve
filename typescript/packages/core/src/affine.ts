/**
 * Affine equations (spec/levels.md, L2): which equations are affine in the unknowns, and their linear forms, with
 * coefficients as symbols or as values.
 *
 * An equation is **affine** in a set of unknowns when each occurs in it only under `$add`, `$sub`, `$neg`, `$mul` with at
 * most one factor that holds an unknown, and `$ratio` with none in its divisor, counting through syms
 * ({@link isAffine}). It is then `Σ cᵥ·v + d = 0`, its left side less its right: a {@link Linear} form, with a
 * coefficient `cᵥ` for each unknown, the sum of its occurrences', and the rest `d`. Both read only what is not an
 * unknown: constants, parameters, bound variables and accepted dims.
 *
 * {@link linearize} computes a linear form over any {@link LinearOps}: determine takes the coefficients as symbols
 * ({@link affineForm}, {@link Symbolic}, poly.ts), to decide rank exactly and the stage of a block's determinant;
 * invoke takes them as values with their taint (invoke.ts), to solve a block by elimination (elimination.ts);
 * {@link numeric} is the plain arithmetic of values; {@link timeOps} the binding times of what each coefficient
 * reads, by which a strategy decides whether a block can be factored at instantiate (strategy.ts). Each walks the
 * same terms, so a block's values satisfy its equations wherever its coefficients are those determine saw.
 * {@link linearRest} is the rest alone, the same value {@link linearize} gives, for a block whose coefficients are
 * already known.
 *
 * @module
 */
import type { Block, Equation } from "./determine.js";
import { BindingTimes, CONSTANTS_ONLY, Evaluator } from "./evaluate.js";
import { RatFunc } from "./poly.js";
import { EXPONENT_LIMIT, Rat } from "./rational.js";
import {
  type BindingTime,
  laterTime,
  partKey,
  partSign,
  printTerm,
  readsVariables,
  type System,
  type Term,
} from "./system.js";

/** Whether a term reads, through syms, an unknown among `unknowns`: a variable, or a part's quotient or remainder. */
export function holdsUnknown(system: Pick<System, "syms">, t: Term, unknowns: ReadonlySet<string>): boolean {
  for (const v of readsVariables(system, t)) if (unknowns.has(v)) return true;
  return false;
}

/** A sym's definition, or `undefined` for a name that is no sym. */
function definition(system: Pick<System, "syms">, name: string): Term | undefined {
  return system.syms.find((s) => s.name === name)?.def;
}

/**
 * Whether a term is affine in `unknowns`: each occurs in it only under `$add`, `$sub`, `$neg`, `$mul` with at most one
 * factor that holds an unknown, and `$ratio` with none in its divisor, counting through syms. A term that holds no
 * unknown is affine, whatever its operators.
 *
 * @example
 * ```ts
 * const u = new Set(["h", "w"]);
 * isAffine(system, parse("[$add, [$mul, k, h], [$ratio, [$sub, w, 1], 2]]"), u); // true
 * isAffine(system, parse("[$mul, h, w]"), u); // false: a product of unknowns
 * isAffine(system, parse("[$ratio, 1, h]"), u); // false: an unknown in a divisor
 * isAffine(system, parse("[$max, h, 1]"), u); // false
 * ```
 */
export function isAffine(system: Pick<System, "syms">, t: Term, unknowns: ReadonlySet<string>): boolean {
  if (!holdsUnknown(system, t, unknowns)) return true;
  switch (t.kind) {
    case "var":
    case "part":
      return true;
    case "sym": {
      const def = definition(system, t.name);
      return def !== undefined && isAffine(system, def, unknowns);
    }
    case "op":
      switch (t.op) {
        case "$add":
        case "$sub":
        case "$neg":
          return t.args.every((a) => isAffine(system, a, unknowns));
        case "$mul": {
          const holding = t.args.filter((a) => holdsUnknown(system, a, unknowns));
          return holding.length === 1 && isAffine(system, holding[0] as Term, unknowns);
        }
        case "$ratio":
          return !holdsUnknown(system, t.args[1] as Term, unknowns) && isAffine(system, t.args[0] as Term, unknowns);
        default:
          return false;
      }
    default:
      return false;
  }
}

/** The arithmetic a linear form is computed in: coefficients as symbols, or as values. */
export interface LinearOps<C> {
  /** A constant. */
  constant(r: Rat): C;
  /** The value of a term that holds no unknown, or `undefined` when it has none. */
  leaf(t: Term): C | undefined;
  /** The sum. */
  add(a: C, b: C): C;
  /** The negation. */
  neg(a: C): C;
  /** The product. */
  mul(a: C, b: C): C;
  /** The reciprocal of a divisor's value, `divisor` the term it is of; `undefined` when it is zero. */
  invert(d: C, divisor: Term): C | undefined;
}

/** A linear form, `Σ cᵥ·v + d`: each unknown's coefficient, and the rest. */
export interface Linear<C> {
  /** Each unknown that occurs, with its coefficient: the sum of its occurrences'. */
  readonly coefs: ReadonlyMap<string, C>;
  /** The rest, `d`. */
  readonly rest: C;
}

function combine<C>(ops: LinearOps<C>, a: Linear<C>, b: Linear<C>): Linear<C> {
  const coefs = new Map(a.coefs);
  for (const [v, c] of b.coefs) {
    const known = coefs.get(v);
    coefs.set(v, known === undefined ? c : ops.add(known, c));
  }
  return { coefs, rest: ops.add(a.rest, b.rest) };
}

function scaleBy<C>(ops: LinearOps<C>, a: Linear<C>, k: C): Linear<C> {
  return { coefs: new Map([...a.coefs].map(([v, c]) => [v, ops.mul(c, k)])), rest: ops.mul(a.rest, k) };
}

function negate<C>(ops: LinearOps<C>, a: Linear<C>): Linear<C> {
  return { coefs: new Map([...a.coefs].map(([v, c]) => [v, ops.neg(c)])), rest: ops.neg(a.rest) };
}

/**
 * The linear form of a term in `unknowns`, over `ops`; `undefined` when the term is not affine in them
 * ({@link isAffine}), or when a value it needs has none, or a divisor is zero. Each unknown's coefficient is
 * computed from the terms over it, in the order written; a term that holds no unknown is a leaf, whose value `ops`
 * gives.
 *
 * @example
 * ```ts
 * // [$add, [$mul, 2, h], [$ratio, [$sub, h, w], 4]] in h and w, over the rationals: h·9/4 − w·1/4 + 0.
 * const f = linearize(system, term, new Set(["h", "w"]), numeric((t) => ev.term(t)));
 * f?.coefs.get("h")?.toString(); // "9/4"
 * ```
 */
export function linearize<C>(
  system: Pick<System, "syms">,
  t: Term,
  unknowns: ReadonlySet<string>,
  ops: LinearOps<C>,
): Linear<C> | undefined {
  if (!holdsUnknown(system, t, unknowns)) {
    const v = ops.leaf(t);
    return v === undefined ? undefined : { coefs: new Map(), rest: v };
  }
  const zero = ops.constant(Rat.ZERO);
  switch (t.kind) {
    case "var":
      return { coefs: new Map([[t.name, ops.constant(Rat.ONE)]]), rest: zero };
    case "part":
      return { coefs: new Map([[partKey(t.part, t.division), ops.constant(Rat.of(BigInt(partSign(t))))]]), rest: zero };
    case "sym": {
      const def = definition(system, t.name);
      return def === undefined ? undefined : linearize(system, def, unknowns, ops);
    }
    case "op": {
      const lin = (a: Term) => linearize(system, a, unknowns, ops);
      switch (t.op) {
        case "$add": {
          let acc: Linear<C> = { coefs: new Map(), rest: zero };
          for (const a of t.args) {
            const f = lin(a);
            if (f === undefined) return undefined;
            acc = combine(ops, acc, f);
          }
          return acc;
        }
        case "$sub": {
          const [a, b] = [lin(t.args[0] as Term), lin(t.args[1] as Term)];
          return a === undefined || b === undefined ? undefined : combine(ops, a, negate(ops, b));
        }
        case "$neg": {
          const a = lin(t.args[0] as Term);
          return a === undefined ? undefined : negate(ops, a);
        }
        case "$mul": {
          const holding = t.args.filter((a) => holdsUnknown(system, a, unknowns));
          if (holding.length !== 1) return undefined;
          const inner = lin(holding[0] as Term);
          if (inner === undefined) return undefined;
          let k = ops.constant(Rat.ONE);
          for (const a of t.args) {
            if (a === holding[0]) continue;
            const v = ops.leaf(a);
            if (v === undefined) return undefined;
            k = ops.mul(k, v);
          }
          return scaleBy(ops, inner, k);
        }
        case "$ratio": {
          const divisor = t.args[1] as Term;
          if (holdsUnknown(system, divisor, unknowns)) return undefined;
          const inner = lin(t.args[0] as Term);
          const d = ops.leaf(divisor);
          if (inner === undefined || d === undefined) return undefined;
          const r = ops.invert(d, divisor);
          return r === undefined ? undefined : scaleBy(ops, inner, r);
        }
        default:
          return undefined;
      }
    }
    default:
      return undefined;
  }
}

/** An equation's sides as terms, left and right: an accepted dim's are its given value, as `given`, and its expression. */
function equationSides(e: Equation): { left: Term | "given"; right: Term } {
  return e.kind === "dim" ? { left: "given", right: e.expr } : { left: e.lhs, right: e.rhs };
}

/**
 * The linear form of an equation in `unknowns`, its left side less its right, over `ops`; `given` is an accepted
 * dim's given value, its left side. `undefined` as for {@link linearize}.
 *
 * @example
 * ```ts
 * // a: [[$add, h, h, 1]], given 7: 7 − (2h + 1), so h's coefficient is −2 and the rest 6.
 * equationLinear(system, eq, new Set(["h"]), numeric((t) => ev.term(t)), Rat.of(7n))?.rest.toString(); // "6"
 * ```
 */
export function equationLinear<C>(
  system: Pick<System, "syms">,
  e: Equation,
  unknowns: ReadonlySet<string>,
  ops: LinearOps<C>,
  given: C,
): Linear<C> | undefined {
  const { left, right } = equationSides(e);
  const l = left === "given" ? { coefs: new Map<string, C>(), rest: given } : linearize(system, left, unknowns, ops);
  const r = linearize(system, right, unknowns, ops);
  return l === undefined || r === undefined ? undefined : combine(ops, l, negate(ops, r));
}

/**
 * The linear forms of a block's equations, in its scope (determine.ts, {@link Block}), over `ops`, in the block's
 * order; `given` gives an accepted dim's given value. `undefined` when one has none ({@link linearize}).
 *
 * @example
 * ```ts
 * const rows = blockLinear(system, block, numeric((t) => ev.term(t)), () => Rat.ZERO);
 * rows?.map((r) => block.unknowns.map((v) => r.coefs.get(v)?.toString() ?? "0")); // [["1", "2"], ["1", "-1"]]
 * ```
 */
export function blockLinear<C>(
  system: Pick<System, "syms">,
  block: Pick<Block, "equations" | "scope">,
  ops: LinearOps<C>,
  given: (e: Equation) => C | undefined,
): Linear<C>[] | undefined {
  const scope = new Set(block.scope);
  const rows: Linear<C>[] = [];
  for (const e of block.equations) {
    const g = given(e);
    if (g === undefined) return undefined;
    const row = equationLinear(system, e, scope, ops, g);
    if (row === undefined) return undefined;
    rows.push(row);
  }
  return rows;
}

/**
 * The rest of a term's linear form in `unknowns`, over `ops`: {@link linearize}'s `rest`, computed without its
 * coefficients, from the same values in the same arithmetic. It is the term's value with every unknown 0. A block
 * factored once (strategy.ts) needs only this at each call. `undefined` as for {@link linearize}.
 *
 * @example
 * ```ts
 * // [$add, [$mul, 2, h], [$ratio, [$sub, 7, w], 4]] in h and w: 7/4.
 * linearRest(system, term, new Set(["h", "w"]), numeric((t) => ev.term(t)))?.toString(); // "7/4"
 * ```
 */
export function linearRest<C>(
  system: Pick<System, "syms">,
  t: Term,
  unknowns: ReadonlySet<string>,
  ops: LinearOps<C>,
): C | undefined {
  if (!holdsUnknown(system, t, unknowns)) return ops.leaf(t);
  const zero = ops.constant(Rat.ZERO);
  const rest = (a: Term) => linearRest(system, a, unknowns, ops);
  switch (t.kind) {
    case "var":
    case "part":
      return zero;
    case "sym": {
      const def = definition(system, t.name);
      return def === undefined ? undefined : rest(def);
    }
    case "op":
      switch (t.op) {
        case "$add": {
          let acc = zero;
          for (const a of t.args) {
            const r = rest(a);
            if (r === undefined) return undefined;
            acc = ops.add(acc, r);
          }
          return acc;
        }
        case "$sub": {
          const [a, b] = [rest(t.args[0] as Term), rest(t.args[1] as Term)];
          return a === undefined || b === undefined ? undefined : ops.add(a, ops.neg(b));
        }
        case "$neg": {
          const a = rest(t.args[0] as Term);
          return a === undefined ? undefined : ops.neg(a);
        }
        case "$mul": {
          const holding = t.args.filter((a) => holdsUnknown(system, a, unknowns));
          if (holding.length !== 1) return undefined;
          const inner = rest(holding[0] as Term);
          if (inner === undefined) return undefined;
          let k = ops.constant(Rat.ONE);
          for (const a of t.args) {
            if (a === holding[0]) continue;
            const v = ops.leaf(a);
            if (v === undefined) return undefined;
            k = ops.mul(k, v);
          }
          return ops.mul(inner, k);
        }
        case "$ratio": {
          const divisor = t.args[1] as Term;
          if (holdsUnknown(system, divisor, unknowns)) return undefined;
          const inner = rest(t.args[0] as Term);
          const d = ops.leaf(divisor);
          if (inner === undefined || d === undefined) return undefined;
          const r = ops.invert(d, divisor);
          return r === undefined ? undefined : ops.mul(inner, r);
        }
        default:
          return undefined;
      }
    default:
      return undefined;
  }
}

/**
 * The rest of an equation's linear form in `unknowns`, its left side less its right, over `ops`: {@link
 * equationLinear}'s `rest`, without its coefficients. `given` is an accepted dim's given value, its left side.
 *
 * @example
 * ```ts
 * // a: [[$add, h, h, 1]], given 7: 7 − (2h + 1), whose rest is 6.
 * equationRest(system, eq, new Set(["h"]), numeric((t) => ev.term(t)), Rat.of(7n))?.toString(); // "6"
 * ```
 */
export function equationRest<C>(
  system: Pick<System, "syms">,
  e: Equation,
  unknowns: ReadonlySet<string>,
  ops: LinearOps<C>,
  given: C,
): C | undefined {
  const { left, right } = equationSides(e);
  const l = left === "given" ? given : linearRest(system, left, unknowns, ops);
  const r = linearRest(system, right, unknowns, ops);
  return l === undefined || r === undefined ? undefined : ops.add(l, ops.neg(r));
}

/**
 * The binding-time arithmetic of a linear form (spec/stages.md, Binding times): each coefficient and the rest as the
 * latest binding time of what computing it reads, as written, whether or not it cancels. A leaf's is its term's;
 * `given`, an accepted dim's, is `call`. A block whose every coefficient is `constant` or `parameter` here reads only
 * constants and parameters in its coefficients, and can be factored at instantiate (strategy.ts).
 *
 * @example
 * ```ts
 * // [$add, h, [$mul, k, w], [$mul, [$add, k, [$sub, n, n]], c]], with k a parameter and n a bound variable: h's is constant, w's parameter,
 * // and c's call, though [$add, k, [$sub, n, n]] is k as a rational function.
 * linearize(system, term, new Set(["h", "w", "c"]), timeOps(system))?.coefs.get("c"); // "call"
 * ```
 */
export function timeOps(system: Pick<System, "syms">): LinearOps<BindingTime> {
  const times = new BindingTimes(system);
  return {
    constant: () => "constant",
    leaf: (t) => times.term(t),
    add: laterTime,
    neg: (a) => a,
    mul: laterTime,
    invert: (d) => d,
  };
}

/** Whether an equation is affine in `unknowns` ({@link isAffine}), both its sides. */
export function equationAffine(system: Pick<System, "syms">, e: Equation, unknowns: ReadonlySet<string>): boolean {
  const { left, right } = equationSides(e);
  return (left === "given" || isAffine(system, left, unknowns)) && isAffine(system, right, unknowns);
}

/**
 * The arithmetic of the rationals over values a leaf function gives: what instantiate and invoke solve a block in.
 * A divisor of 0 has no reciprocal.
 *
 * @example
 * ```ts
 * numeric((t) => ev.term(t)).invert(Rat.ZERO, divisor); // undefined
 * ```
 */
export function numeric(leaf: (t: Term) => Rat | undefined): LinearOps<Rat> {
  return {
    constant: (r) => r,
    leaf,
    add: (a, b) => a.add(b),
    neg: (a) => a.neg(),
    mul: (a, b) => a.mul(b),
    invert: (d) => Rat.ONE.div(d),
  };
}

/**
 * Converts terms that hold no unknown to rational functions of what they read (spec/levels.md, L2: Rank; L5:
 * Coefficients). A term that reads only constants is its value, as at resolve: `[$max, 1, 2]` is 2. A parameter or a
 * variable is a symbol, by its name; a sym is its definition; `$add`, `$sub`, `$neg`, `$mul`
 * and `$ratio` are the field's operations; a power whose exponent is a constant integer is a product of its base with
 * itself, or the reciprocal of one, and `[$pow, b, 0]` is 1. A power whose constant exponent is past the bound's exponent
 * limit in magnitude ({@link EXPONENT_LIMIT}) is its base when the exponent is odd and its base squared when it is
 * even: its value wherever it is bounded (spec/levels.md, L5: Coefficients), so `[$pow, k, -71]` is `k`. Any other term is
 * one symbol, the same for terms written the same way: its printed form.
 */
export class Symbolic {
  private readonly system: Pick<System, "syms">;
  private readonly constants: Evaluator;
  private readonly times: BindingTimes;
  private readonly symbolTerms = new Map<string, Term>();

  constructor(system: Pick<System, "syms">) {
    this.system = system;
    this.constants = new Evaluator(system, CONSTANTS_ONLY);
    this.times = new BindingTimes(system);
  }

  /** The binding time of a term. */
  time(t: Term): BindingTime {
    return this.times.term(t);
  }

  /** The term a symbol stands for: a parameter, a variable, or a term taken as one symbol. */
  symbolTerm(s: string): Term | undefined {
    return this.symbolTerms.get(s);
  }

  /**
   * The stage of a determinant (spec/levels.md, L2: Determinacy): that of its numerator, in lowest terms, since its
   * denominator is nonzero by `$ratio`'s own requirement. That is `constant` when the numerator is a constant, and
   * otherwise the latest binding time of the symbols it reads.
   *
   * @example
   * ```ts
   * // k a parameter, n a variable: [$add, k, [$sub, n, n]] is k, and so is [$ratio, [$mul, k, n], n]; k/n is decided by k.
   * symbolic.stage(symbolic.term(parse("[$add, k, [$sub, n, n]]"))); // "parameter"
   * symbolic.stage(symbolic.term(parse("[$ratio, k, n]"))); // "parameter"
   * ```
   */
  stage(f: RatFunc): BindingTime {
    const numerator = f.reduced().num;
    if (numerator.constant() !== undefined) return "constant";
    return numerator.symbols().reduce<BindingTime>((acc, s) => {
      const t = this.symbolTerm(s);
      return laterTime(acc, t === undefined ? "call" : this.times.term(t));
    }, "constant");
  }

  /** The symbol a term stands for, remembered with its term. */
  private symbol(name: string, t: Term): RatFunc {
    this.symbolTerms.set(name, t);
    return RatFunc.symbol(name);
  }

  /**
   * A term that holds no unknown, as a rational function.
   *
   * @example
   * ```ts
   * new Symbolic(system).term(parse("[$mul, [$pow, t, 2], [$ratio, 1, t]]")).toString(); // "(1*t^2) / (1*t)"
   * ```
   */
  term(t: Term): RatFunc {
    const opaque = () => this.symbol(printTerm(t), t);
    // A term that reads only constants is its value, as at resolve.
    if (t.kind !== "const" && this.times.term(t) === "constant") {
      const v = this.constants.term(t);
      if (v !== undefined) return RatFunc.constant(v);
    }
    switch (t.kind) {
      case "const":
        return RatFunc.constant(t.value);
      case "param":
      case "var":
        return this.symbol(t.name, t);
      case "sym": {
        const def = definition(this.system, t.name);
        return def === undefined ? opaque() : this.term(def);
      }
      case "if":
      case "part":
        return opaque();
      case "op": {
        const args = t.args.map((a) => this.term(a));
        const [a, b] = args as [RatFunc, RatFunc];
        switch (t.op) {
          case "$add":
            return args.reduce((x, y) => x.add(y));
          case "$mul":
            return args.reduce((x, y) => x.mul(y));
          case "$sub":
            return a.sub(b);
          case "$neg":
            return a.neg();
          case "$ratio":
            return a.div(b) ?? opaque();
          case "$pow": {
            const exponent = t.args[1] as Term;
            const k = this.times.term(exponent) === "constant" ? this.constants.term(exponent) : undefined;
            if (!k?.isInteger()) return opaque();
            // Past the exponent limit, a power is bounded only where its base is 0, 1 or −1, and there it is its
            // base when the exponent is odd, and its base squared when it is even, whatever the exponent's sign.
            if (k.num > EXPONENT_LIMIT || -k.num > EXPONENT_LIMIT) return k.num % 2n === 0n ? a.mul(a) : a;
            return a.pow(Number(k.num)) ?? opaque();
          }
          default:
            return opaque();
        }
      }
    }
  }

  /** The arithmetic of coefficients as symbols. */
  ops(): LinearOps<RatFunc> {
    return {
      constant: (r) => RatFunc.constant(r),
      leaf: (t) => this.term(t),
      add: (a, b) => a.add(b),
      neg: (a) => a.neg(),
      mul: (a, b) => a.mul(b),
      invert: (d) => RatFunc.constant(Rat.ONE).div(d),
    };
  }
}

/**
 * The affine form of an equation in `unknowns`, its coefficients as symbols, with only the unknowns whose
 * coefficient is not zero; `undefined` when the equation is not affine in them. Its rest is a symbol too: an
 * accepted dim's given value is the symbol `$given:` and its path.
 *
 * @example
 * ```ts
 * // a: [[$add, h, [$mul, k, w]]], with k a parameter:
 * const f = affineForm(new Symbolic(system), system, eq, new Set(["h", "w"]));
 * [...(f?.keys() ?? [])]; // ["h", "w"]
 * f?.get("w")?.toString(); // "-1*k"
 * ```
 */
export function affineForm(
  symbolic: Symbolic,
  system: Pick<System, "syms">,
  e: Equation,
  unknowns: ReadonlySet<string>,
): Map<string, RatFunc> | undefined {
  if (!equationAffine(system, e, unknowns)) return undefined;
  const given = RatFunc.symbol(`$given:${e.at}`);
  const f = equationLinear(system, e, unknowns, symbolic.ops(), given);
  if (f === undefined) return undefined;
  return new Map([...f.coefs].filter(([, c]) => !c.isZero()));
}

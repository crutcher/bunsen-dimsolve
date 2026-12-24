/**
 * Forward evaluation (spec/levels.md, Principles: One meaning): the value of a term, given the values of the
 * names it reads. It is total, apart from an operand outside the membership its operator puts on it
 * (spec/format.md, Operand memberships), and a value past the bound (spec/stages.md, Values past the bound): in
 * either case the operator has no value.
 *
 * {@link applyOperator} and {@link OPERAND_REQUIREMENTS} are the operators' meaning, shared by every stage, and
 * {@link applyOperator} is where every computed value meets the bound; {@link Evaluator} evaluates whole terms over an
 * {@link Env}, each sym from its definition, once.
 *
 * @module
 */
import { Membership } from "./membership.js";
import { EXPONENT_LIMIT, Rat } from "./rational.js";
import type { Relation } from "./syntax.js";
import type { ArithOperator, BindingTime, Rel, System, Term } from "./system.js";
import { laterTime } from "./system.js";

/** A requirement an operator puts on one of its operands. */
export interface OperandRequirement {
  /** The operand's index, the operator not counted. */
  readonly index: number;
  /** The membership the operand must be in. */
  readonly membership: Membership;
  /** Whether it applies only where the exponent, argument 1, is negative: the base of `$pow`. */
  readonly whenExponentNegative: boolean;
}

/** The requirements each operator puts on its operands, in the order forward evaluation checks them. */
export const OPERAND_REQUIREMENTS: Readonly<Record<ArithOperator, readonly OperandRequirement[]>> = {
  $add: [],
  $mul: [],
  $sub: [],
  $neg: [],
  $ratio: [{ index: 1, membership: Membership.RAT_NE_0, whenExponentNegative: false }],
  $div: [{ index: 1, membership: Membership.RAT_GT_0, whenExponentNegative: false }],
  $mod: [{ index: 1, membership: Membership.RAT_GT_0, whenExponentNegative: false }],
  $floor: [],
  $ceil: [],
  $min: [],
  $max: [],
  $abs: [],
  $pow: [
    { index: 1, membership: Membership.INT, whenExponentNegative: false },
    { index: 0, membership: Membership.RAT_NE_0, whenExponentNegative: true },
  ],
};

/**
 * The index of the first operand of `op` whose requirement applies and fails on these values, or `undefined` when
 * none does.
 */
export function failedOperand(op: ArithOperator, args: readonly Rat[]): number | undefined {
  for (const r of OPERAND_REQUIREMENTS[op]) {
    const v = args[r.index];
    if (v === undefined) continue;
    if (r.whenExponentNegative && !((args[1]?.sign() ?? 0) < 0)) continue;
    if (!r.membership.contains(v)) return r.index;
  }
  return undefined;
}

function floorDiv(e: Rat, c: Rat): Rat {
  const q = e.div(c);
  if (q === undefined) throw new RangeError("a divisor of 0 reached floorDiv");
  return Rat.of(q.floor());
}

/**
 * What applying an operator to its operands' values gives: its value, the index of the first operand that fails
 * its requirement, or that its value is past the bound.
 */
export type Applied =
  | { readonly kind: "value"; readonly value: Rat }
  | { readonly kind: "operand"; readonly index: number }
  /**
   * The value, or a partial result of a `$add` or a `$mul` taken from the left, is past the bound. `reads` is the number
   * of operands, from the first, that the first value past the bound is computed from: all of them for the result.
   */
  | { readonly kind: "bound"; readonly reads: number };

/**
 * Whether `base ^ exponent` is past the bound, decided from sizes alone, before computing it, where the exponent is
 * large. A power with an exponent past the exponent limit in magnitude is bounded only when its base is -1, 0 or 1
 * (spec/format.md, Numbers).
 */
function powerPastBound(base: Rat, exponent: bigint): boolean {
  const k = exponent < 0n ? -exponent : exponent;
  if (k <= EXPONENT_LIMIT) return false;
  return !(base.den === 1n && base.num >= -1n && base.num <= 1n);
}

/**
 * A `$add` or a `$mul` taken from the left (spec/format.md, Operators): `[$add, a, b, c]` is `(a + b) + c`, and each partial
 * result, here `a + b`, is a value, bounded as the result is. Gives the result, or the first value past the bound,
 * with the number of operands it reads.
 *
 * @example
 * ```ts
 * const n = Rat.of(2n ** 30n);
 * boundedFold("$mul", [n, n, Rat.ONE.div(n) as Rat]); // { kind: "bound", reads: 2 }: n·n is past the bound
 * boundedFold("$mul", [Rat.ONE.div(n) as Rat, n, n]); // { kind: "value", value: 2^30 }
 * ```
 */
export function boundedFold(op: "$add" | "$mul", args: readonly Rat[]): Applied {
  let acc = args[0] as Rat;
  for (const [i, x] of args.entries()) {
    if (i === 0) continue;
    acc = op === "$add" ? acc.add(x) : acc.mul(x);
    if (!acc.isBounded()) return { kind: "bound", reads: i + 1 };
  }
  return { kind: "value", value: acc };
}

/** An operator's value on operands that meet its requirements, unbounded. */
function compute(op: ArithOperator, args: readonly Rat[]): Rat {
  const [a, b] = args as [Rat, Rat];
  switch (op) {
    case "$add":
      return args.reduce((x, y) => x.add(y));
    case "$mul":
      return args.reduce((x, y) => x.mul(y));
    case "$sub":
      return a.sub(b);
    case "$neg":
      return a.neg();
    case "$ratio":
      return a.div(b) ?? Rat.ZERO;
    case "$div":
      return floorDiv(a, b);
    case "$mod":
      return a.sub(b.mul(floorDiv(a, b)));
    case "$floor":
      return Rat.of(a.floor());
    case "$ceil":
      return Rat.of(-a.neg().floor());
    case "$min":
      return args.reduce((x, y) => (y.compare(x) < 0 ? y : x));
    case "$max":
      return args.reduce((x, y) => (y.compare(x) > 0 ? y : x));
    case "$abs":
      return a.abs();
    case "$pow":
      return a.pow(b.num) ?? Rat.ZERO;
  }
}

/**
 * Applies an operator to its operands' values, each bounded: its value, the first operand that fails its
 * requirement, or that its value is past the bound. A `$add` or a `$mul` is taken from the left, and each partial result
 * is a value, bounded as the result is ({@link boundedFold}). Nothing else on the way to a value is one: an
 * operation's own arithmetic is not, so `[$mul, 2/3, 3/2]` is 1. A power is decided from sizes before it is computed, so
 * `[$pow, 9, [$pow, 9, 9]]` is past the bound at once; its partial powers are bounded when it is.
 *
 * @example
 * ```ts
 * apply("$mul", [Rat.of(2n ** 30n), Rat.of(2n ** 30n)]); // { kind: "bound", reads: 2 }
 * apply("$mul", [Rat.of(2n ** 30n), Rat.of(2n ** 30n), Rat.of(1n, 2n ** 30n)]); // { kind: "bound", reads: 2 }
 * apply("$mul", [Rat.of(1n, 2n ** 30n), Rat.of(2n ** 30n), Rat.of(2n ** 30n)]); // { kind: "value", value: 2^30 }
 * apply("$ratio", [Rat.ONE, Rat.ZERO]); // { kind: "operand", index: 1 }
 * ```
 */
export function apply(op: ArithOperator, args: readonly Rat[]): Applied {
  const failed = failedOperand(op, args);
  if (failed !== undefined) return { kind: "operand", index: failed };
  if (op === "$add" || op === "$mul") return boundedFold(op, args);
  const all: Applied = { kind: "bound", reads: args.length };
  if (op === "$pow" && powerPastBound(args[0] as Rat, (args[1] as Rat).num)) return all;
  const value = compute(op, args);
  return value.isBounded() ? { kind: "value", value } : all;
}

/**
 * Applies an operator to its operands' values: its value, or `undefined` when an operand fails its requirement or
 * the value is past the bound ({@link apply} tells the two apart).
 *
 * @example
 * ```ts
 * applyOperator("$ratio", [Rat.of(3n), Rat.of(2n)])?.toString(); // "3/2"
 * applyOperator("$ratio", [Rat.of(3n), Rat.ZERO]); // undefined
 * applyOperator("$mod", [Rat.of(-7n), Rat.of(3n)])?.toString(); // "2": floored
 * applyOperator("$pow", [Rat.of(9n), Rat.of(387420489n)]); // undefined: past the bound
 * ```
 */
export function applyOperator(op: ArithOperator, args: readonly Rat[]): Rat | undefined {
  const r = apply(op, args);
  return r.kind === "value" ? r.value : undefined;
}

/**
 * Whether a relation holds between two values.
 *
 * @example
 * ```ts
 * holds("$le", Rat.ONE, Rat.ONE); // true
 * ```
 */
export function holds(rel: Relation, a: Rat, b: Rat): boolean {
  const c = a.compare(b);
  switch (rel) {
    case "$eq":
      return c === 0;
    case "$ne":
      return c !== 0;
    case "$lt":
      return c < 0;
    case "$le":
      return c <= 0;
    case "$gt":
      return c > 0;
    case "$ge":
      return c >= 0;
  }
}

/** The values of the names a term may read: parameters and variables. A sym is evaluated from its definition. */
export interface Env {
  /** A parameter's value, or `undefined` when it is not known. */
  param(name: string): Rat | undefined;
  /** A variable's value, or `undefined` when it is not known. */
  variable(name: string): Rat | undefined;
}

/** The environment in which only constants are known: resolve's. */
export const CONSTANTS_ONLY: Env = { param: () => undefined, variable: () => undefined };

/**
 * Evaluates terms of one system forward, over an {@link Env}. Each sym is evaluated once, from its definition.
 *
 * @example
 * ```ts
 * const ev = new Evaluator(system, { param: (n) => (n === "tile" ? Rat.of(4n) : undefined), variable: () => undefined });
 * ev.term(system.syms[0].def); // the first sym's value, or undefined
 * ```
 */
export class Evaluator {
  private readonly syms = new Map<string, Rat | undefined>();
  private readonly system: Pick<System, "syms">;
  private readonly env: Env;

  constructor(system: Pick<System, "syms">, env: Env) {
    this.system = system;
    this.env = env;
  }

  /** A sym's value. */
  sym(name: string): Rat | undefined {
    if (this.syms.has(name)) return this.syms.get(name);
    const decl = this.system.syms.find((s) => s.name === name);
    const v = decl === undefined ? undefined : this.term(decl.def);
    this.syms.set(name, v);
    return v;
  }

  /** A term's value, or `undefined` when it has none. */
  term(t: Term): Rat | undefined {
    switch (t.kind) {
      case "const":
        return t.value;
      case "param":
        return this.env.param(t.name);
      case "var":
        return this.env.variable(t.name);
      case "sym":
        return this.sym(t.name);
      case "op": {
        const args: Rat[] = [];
        for (const a of t.args) {
          const v = this.term(a);
          if (v === undefined) return undefined;
          args.push(v);
        }
        return applyOperator(t.op, args);
      }
      case "if": {
        const c = this.rel(t.cond);
        if (c === undefined) return undefined;
        return this.term(c ? t.then : t.else);
      }
      case "part":
        // Forward, a division's term is its written term's value; a part written nowhere has none here.
        return t.written === undefined ? undefined : this.term(t.written);
    }
  }

  /**
   * Whether a node is past the bound: an operator whose operands have values, and whose own value is past the
   * bound. Any other node, and one whose operands don't all have values, is not.
   */
  pastBound(t: Term): boolean {
    if (t.kind !== "op") return false;
    const args: Rat[] = [];
    for (const a of t.args) {
      const v = this.term(a);
      if (v === undefined) return false;
      args.push(v);
    }
    return apply(t.op, args).kind === "bound";
  }

  /** Whether a relation holds, or `undefined` when a side has no value. */
  rel(r: Rel): boolean | undefined {
    const a = this.term(r.lhs);
    const b = this.term(r.rhs);
    return a === undefined || b === undefined ? undefined : holds(r.rel, a, b);
  }
}

/**
 * The binding times of one system's terms (spec/stages.md, Binding times): a term's is the latest of its inputs',
 * a sym's that of its definition.
 */
export class BindingTimes {
  private readonly syms = new Map<string, BindingTime>();
  private readonly system: Pick<System, "syms">;

  constructor(system: Pick<System, "syms">) {
    this.system = system;
  }

  /** A term's binding time. */
  term(t: Term): BindingTime {
    switch (t.kind) {
      case "const":
        return "constant";
      case "param":
        return "parameter";
      case "var":
        return "call";
      case "sym": {
        const known = this.syms.get(t.name);
        if (known !== undefined) return known;
        const decl = this.system.syms.find((s) => s.name === t.name);
        const bt = decl === undefined ? "call" : this.term(decl.def);
        this.syms.set(t.name, bt);
        return bt;
      }
      case "op":
        return t.args.reduce<BindingTime>((acc, a) => laterTime(acc, this.term(a)), "constant");
      case "if":
        return laterTime(this.rel(t.cond), laterTime(this.term(t.then), this.term(t.else)));
      case "part":
        // An opened division's dividend reads a variable.
        return "call";
    }
  }

  /** A relation's binding time: its sides'. */
  rel(r: Rel): BindingTime {
    return laterTime(this.term(r.lhs), this.term(r.rhs));
  }

  /** Whether a term is parameter-time: constant or parameter. */
  parameterTime(t: Term): boolean {
    return this.term(t) !== "call";
  }
}

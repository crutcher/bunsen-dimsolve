/**
 * Triangular inversion (spec/levels.md, L1 and L5): the way down from an equation's side to the one unknown in it,
 * the value each node on the way must take, and the requirements each step puts on its operands.
 *
 * An equation **defines** an unknown when the unknown occurs in it once, counting through syms, every other
 * variable it reads is bound, and each operator on the way down from the side that holds it can be inverted for
 * it: `$add`, `$sub` and `$neg` always; `$mul` when every other factor is nonzero; `$ratio` with the unknown in the numerator when
 * the divisor is nonzero, and with the unknown in the divisor when the numerator is nonzero. With the unknown in the
 * divisor, the value the quotient must take must be nonzero too. From L5, `$pow` is inverted too
 * ({@link INVERTIBLE_L5}): with the unknown in the base, by an exact root, when the exponent is in
 * `{domain: int, ne: 0}` where the base's {@link Sign} is known, and in `{domain: int, mod: 2, rem: 1}` where it
 * isn't; with the unknown in the exponent, by an exact log, when the base is in `{domain: rat, gt: 0, ne: 1}`. A value
 * with no exact root or log there leaves the unknown with none: the step's `inverse` ({@link Inverted}).
 * {@link findWay} finds the way, {@link stepRequirements} lists each step's requirements, and {@link invertStep}
 * gives the value one step down.
 *
 * A {@link Way} goes through syms without stopping: a sym on the way takes the value of its definition, so each
 * {@link Step} is an operator, and its **child**, the next node that takes a value, is the next step's operator or
 * the unknown itself. Determine (determine.ts) decides each requirement at its binding time; instantiate and invoke
 * check the rest on values.
 *
 * @module
 */
import { Membership } from "./membership.js";
import type { Path } from "./path.js";
import { Rat } from "./rational.js";
import {
  type ArithOperator,
  type BindingTime,
  laterTime,
  type OpTerm,
  partKey,
  type System,
  type Term,
} from "./system.js";

/** The operators L1 inverts. */
export const INVERTIBLE: ReadonlySet<ArithOperator> = new Set(["$add", "$sub", "$neg", "$mul", "$ratio"]);

/** The operators L5 inverts: L1's, and `$pow`, by exact roots and exact logs (spec/levels.md, L5). */
export const INVERTIBLE_L5: ReadonlySet<ArithOperator> = new Set([...INVERTIBLE, "$pow"]);

/**
 * The sign of a power's base, where its declared membership gives one (spec/levels.md, L5): `1` where it excludes
 * the negative numbers, `-1` where it excludes the positive ones. It picks one of an even root's two values.
 */
export type Sign = 1 | -1;

/**
 * The sign of a power's base, as written: known when it is a variable, or a sym, whose declared membership excludes
 * the negative numbers (`ge` or `gt` at 0 or above), giving `1`, or the positive numbers (`le` or `lt` at 0 or below),
 * giving `-1`; `undefined` otherwise.
 *
 * @example
 * ```ts
 * // With `for_some: {h: {domain: int, ge: 1}, w: {domain: int}}`:
 * baseSign(system, { kind: "var", name: "h", at: "" }); // 1
 * baseSign(system, { kind: "var", name: "w", at: "" }); // undefined
 * ```
 */
export function baseSign(system: Pick<System, "syms" | "variables">, base: Term): Sign | undefined {
  const m =
    base.kind === "var"
      ? system.variables.find((v) => v.name === base.name)?.membership
      : base.kind === "sym"
        ? system.syms.find((s) => s.name === base.name)?.membership
        : undefined;
  if (m?.lower !== undefined && m.lower.value.sign() >= 0) return 1;
  if (m?.upper !== undefined && m.upper.value.sign() <= 0) return -1;
  return undefined;
}

/** One step on the way down: an operator, and the argument that holds the unknown. */
export interface Step {
  /** The operator term. */
  readonly node: OpTerm;
  /** The index of the argument that holds the unknown, the operator not counted. */
  readonly index: number;
  /**
   * The binding time of the value this node must take: the latest of the other side's, and of every other
   * operand on the way above it.
   */
  readonly time: BindingTime;
  /** For a `$pow` with the unknown in its base, the base's sign, where it is known ({@link baseSign}). */
  readonly sign?: Sign | undefined;
}

/** The way down from an equation's side to its unknown. */
export interface Way {
  /** The steps, from the side's top to the unknown's parent. Empty when the side is the unknown, through syms. */
  readonly steps: readonly Step[];
}

/** A requirement that inverting one step puts on a value, beside the operator's own. */
export type StepRequirement =
  /**
   * The operand at `index` must be in `membership`: an other factor of `$mul`, or the numerator of `$ratio`,
   * nonzero; a power's exponent, for a root, or its base, for a log (spec/levels.md, L5).
   */
  | { readonly kind: "operand"; readonly index: number; readonly membership: Membership }
  /** The divisor of `$ratio`, with the unknown in the numerator, must be nonzero: the operator's own requirement. */
  | { readonly kind: "divisor"; readonly index: 1 }
  /** The value the quotient must take must be nonzero: `$ratio`, with the unknown in the divisor. */
  | { readonly kind: "quotient" };

/**
 * The number of times variable `name` occurs in a term, counting through syms: each reference to a sym counts the
 * occurrences in its definition.
 *
 * @example
 * ```ts
 * // With `let: {s: [$add, h, h]}` and `accepts: {a: [[$add, h, [$mul, 2, s]]]}`:
 * occurrences(system, system.accepts[0].dims[0], "h"); // 3
 * ```
 */
export function occurrences(system: Pick<System, "syms">, t: Term, name: string): number {
  switch (t.kind) {
    case "var":
      return t.name === name ? 1 : 0;
    case "sym": {
      const decl = system.syms.find((s) => s.name === t.name);
      return decl === undefined ? 0 : occurrences(system, decl.def, name);
    }
    case "op":
      return t.args.reduce((n, a) => n + occurrences(system, a, name), 0);
    case "if":
      return [t.cond.lhs, t.cond.rhs, t.then, t.else].reduce((n, u) => n + occurrences(system, u, name), 0);
    case "part":
      return partKey(t.part, t.division) === name ? 1 : 0;
    case "const":
    case "param":
      return 0;
  }
}

/**
 * A sym's definition, followed until the term is not a sym: the node that takes the sym's value.
 *
 * @example
 * ```ts
 * // With `let: {s: [$add, h, 1], r: s}`:
 * throughSyms(system, { kind: "sym", name: "r", at: "" }).at; // "let.s"
 * ```
 */
export function throughSyms(system: Pick<System, "syms">, t: Term): Term {
  let u = t;
  for (let seen = 0; u.kind === "sym" && seen <= system.syms.length; seen++) {
    const name = u.name;
    const decl = system.syms.find((s) => s.name === name);
    if (decl === undefined) break;
    u = decl.def;
  }
  return u;
}

/**
 * The way down from `side` to the one occurrence of variable `name` in it, through syms, when each operator on it
 * is one of `invertible`, L1's by default; `undefined` otherwise. The side must hold the variable exactly once
 * ({@link occurrences}). `time` gives a term's binding time, and `top` that of the value the side must take: the
 * other side's. A `$pow` step with the unknown in its base carries the base's {@link Sign}.
 *
 * @example
 * ```ts
 * // With `accepts: {a: [[$add, [$mul, h, tile], 2]]}`:
 * findWay(system, system.accepts[0].dims[0], "h", (t) => times.term(t), "call")?.steps.map((s) => [s.node.op, s.index]);
 * // [["$add", 0], ["$mul", 0]]
 * ```
 */
export function findWay(
  system: Pick<System, "syms" | "variables">,
  side: Term,
  name: string,
  time: (t: Term) => BindingTime,
  top: BindingTime,
  invertible: ReadonlySet<ArithOperator> = INVERTIBLE,
): Way | undefined {
  const steps: Step[] = [];
  let valueTime = top;
  let t = throughSyms(system, side);
  for (;;) {
    if (t.kind === "var") return t.name === name ? { steps } : undefined;
    if (t.kind === "part") {
      if (partKey(t.part, t.division) !== name) return undefined;
      // A `$ceil` is its quotient negated: one more step, with no operand but the unknown.
      if (t.written?.op === "$ceil") steps.push({ node: t.written, index: 0, time: valueTime });
      return { steps };
    }
    if (t.kind !== "op" || !invertible.has(t.op)) return undefined;
    const index = t.args.findIndex((a) => occurrences(system, a, name) > 0);
    if (index < 0) return undefined;
    const sign = t.op === "$pow" && index === 0 ? baseSign(system, t.args[0] as Term) : undefined;
    steps.push(sign === undefined ? { node: t, index, time: valueTime } : { node: t, index, time: valueTime, sign });
    for (const [j, a] of t.args.entries()) {
      if (j !== index) valueTime = laterTime(valueTime, time(a));
    }
    t = throughSyms(system, t.args[index] as Term);
  }
}

/**
 * The requirements of inverting a step, in the order of the operands they are on, the quotient last. A root's
 * exponent must be in `{domain: int, ne: 0}` where the base's sign is known, and in `{domain: int, mod: 2, rem: 1}`
 * where it isn't; a log's base in `{domain: rat, gt: 0, ne: 1}` (spec/levels.md, L5).
 *
 * @example
 * ```ts
 * stepRequirements({ node: productOf2HK, index: 1 }); // [$mul, 2, h, k], for h
 * // [{ kind: "operand", index: 0, membership: RAT_NE_0 }, { kind: "operand", index: 2, membership: RAT_NE_0 }]
 * stepRequirements({ node: quotientOf6Q, index: 1 }); // [$ratio, 6, q], for q
 * // [{ kind: "operand", index: 0, membership: RAT_NE_0 }, { kind: "quotient" }]
 * stepRequirements({ node: powerOfHK, index: 0 }); // [$pow, h, k], for h, its sign unknown
 * // [{ kind: "operand", index: 1, membership: INT_ODD }]
 * ```
 */
export function stepRequirements(step: Pick<Step, "node" | "index" | "sign">): StepRequirement[] {
  const { node, index } = step;
  const nonzero = (j: number): StepRequirement => ({ kind: "operand", index: j, membership: Membership.RAT_NE_0 });
  switch (node.op) {
    case "$mul":
      return node.args.flatMap((_, j) => (j === index ? [] : [nonzero(j)]));
    case "$ratio":
      return index === 0 ? [{ kind: "divisor", index: 1 }] : [nonzero(0), { kind: "quotient" }];
    case "$pow":
      return index === 0
        ? [
            {
              kind: "operand",
              index: 1,
              membership: step.sign === undefined ? Membership.INT_ODD : Membership.INT_NE_0,
            },
          ]
        : [{ kind: "operand", index: 0, membership: Membership.RAT_GT_0_NE_1 }];
    default:
      return [];
  }
}

/**
 * The membership a requirement's value must be in: an operand's own, and `{domain: rat, ne: 0}` for a divisor and a
 * quotient.
 *
 * @example
 * ```ts
 * requirementMembership({ kind: "quotient" }).data(); // { domain: "rat", ne: 0 }
 * ```
 */
export function requirementMembership(r: StepRequirement): Membership {
  return r.kind === "operand" ? r.membership : Membership.RAT_NE_0;
}

/**
 * The path a requirement of a step is reported at: its operand's term path, or the quotient's.
 *
 * @example
 * ```ts
 * requirementAt(step, { kind: "quotient" }); // "rules.ratio.$eq[0]"
 * ```
 */
export function requirementAt(step: Pick<Step, "node">, r: StepRequirement): Path {
  return r.kind === "quotient" ? step.node.at : (step.node.args[r.kind === "divisor" ? 1 : r.index] as Term).at;
}

/**
 * The value the argument at `index` must take, given the value `v` its operator must take and the values of its
 * other arguments (`args[index]` is ignored), or `undefined` when a requirement of the step fails.
 *
 * @example
 * ```ts
 * invertStep("$sub", 1, Rat.of(3n), [Rat.of(10n), Rat.ZERO])?.toString(); // "7": 10 - 7 = 3
 * invertStep("$ratio", 1, Rat.of(3n), [Rat.of(6n), Rat.ZERO])?.toString(); // "2": 6 / 2 = 3
 * invertStep("$mul", 0, Rat.of(6n), [Rat.ZERO, Rat.ZERO]); // undefined: the other factor is 0
 * ```
 */
export function invertStep(
  op: ArithOperator,
  index: number,
  v: Rat,
  args: readonly Rat[],
  sign?: Sign | undefined,
): Rat | undefined {
  const r = invertBounded(op, index, v, args, sign);
  return r.kind === "value" ? r.value : undefined;
}

/**
 * What inverting one step gives ({@link invertStep}), telling apart a requirement that fails (`none`), a partial
 * result past the bound (`bound`, with the indices of the arguments it reads, `index` standing for `v`), and a power's
 * value with no exact root or log (`inverse`: spec/levels.md, L5).
 */
export type Inverted =
  | { readonly kind: "value"; readonly value: Rat }
  | { readonly kind: "none" }
  | { readonly kind: "bound"; readonly reads: readonly number[] }
  | { readonly kind: "inverse" };

/**
 * Inverts one step, through the partial results of a `$add` or a `$mul` (spec/stages.md, Values past the bound). The way
 * down goes through the partials between the top and the unknown: when `[$add, x, a, b]` must be `v`, the partial `x + a`
 * is `v − b`, and then `x` is `v − b − a`. The partials to the unknown's left are taken forward: in `[$add, a, b, x]`,
 * `a + b` is checked before `x` is `v − (a + b)`. Each partial is a value, and one past the bound leaves the unknown
 * with none. The value the argument itself must take is not checked here: it is the next node's.
 *
 * @example
 * ```ts
 * const big = Rat.of(2n ** 53n - 1n);
 * invertBounded("$add", 0, Rat.of(5n), [Rat.ZERO, big, big.neg()]); // { kind: "bound", reads: [0, 2] }: x + big = 5 + big
 * invertBounded("$add", 1, Rat.of(5n), [big.neg(), Rat.ZERO, big]); // { kind: "value", value: 5 }
 * invertBounded("$pow", 0, Rat.of(7n), [Rat.ZERO, Rat.of(2n)], 1); // { kind: "inverse" }: 7 is no square
 * ```
 */
export function invertBounded(
  op: ArithOperator,
  index: number,
  v: Rat,
  args: readonly Rat[],
  sign?: Sign | undefined,
): Inverted {
  if (op === "$pow") return index === 0 ? root(v, args[1] as Rat, sign) : log(v, args[0] as Rat);
  if ((op === "$add" || op === "$mul") && args.length > 2) return invertFold(op, index, v, args);
  const value = invertBinary(op, index, v, args);
  return value === undefined ? { kind: "none" } : { kind: "value", value };
}

function invertFold(op: "$add" | "$mul", index: number, v: Rat, args: readonly Rat[]): Inverted {
  const undo = (x: Rat, y: Rat) => (op === "$add" ? x.sub(y) : x.div(y));
  const range = (from: number, to: number) => Array.from({ length: to - from }, (_, i) => from + i);
  // The partials to the unknown's left, forward: a₀ ∘ a₁, …, up to a₀ ∘ … ∘ a_{index−1}.
  let left: Rat | undefined;
  for (let k = 0; k < index; k++) {
    const a = args[k] as Rat;
    left = left === undefined ? a : op === "$add" ? left.add(a) : left.mul(a);
    if (!left.isBounded()) return { kind: "bound", reads: range(0, k + 1) };
  }
  // Down from the top: the partial through a_{k−1} is the one through a_k, undone by a_k.
  let cur: Rat | undefined = v;
  for (let k = args.length - 1; k > index; k--) {
    cur = undo(cur, args[k] as Rat);
    if (cur === undefined) return { kind: "none" };
    if (k - 1 >= 1 && !cur.isBounded()) return { kind: "bound", reads: [index, ...range(k, args.length)] };
  }
  const value = left === undefined ? cur : undo(cur, left);
  return value === undefined ? { kind: "none" } : { kind: "value", value };
}

function invertBinary(op: ArithOperator, index: number, v: Rat, args: readonly Rat[]): Rat | undefined {
  const others = args.filter((_, j) => j !== index);
  switch (op) {
    case "$add":
      return others.reduce((x, y) => x.sub(y), v);
    case "$sub":
      return index === 0 ? v.add(args[1] as Rat) : (args[0] as Rat).sub(v);
    case "$neg":
    case "$ceil":
      return v.neg();
    case "$mul":
      return others.reduce<Rat | undefined>((x, y) => x?.div(y), v);
    case "$ratio":
      if (index === 0) return (args[1] as Rat).isZero() ? undefined : v.mul(args[1] as Rat);
      // The divisor b with a / b = v: none when a or v is 0.
      return (args[0] as Rat).isZero() ? undefined : (args[0] as Rat).div(v);
    default:
      return undefined;
  }
}

/**
 * The base `b` with `bᵏ = v` (spec/levels.md, L5): for a negative `k`, the `−k`-th root of `1/v`, which has none when
 * `v` is 0. An odd root is the one real root, of either sign; an even root of a positive value is `r` or `−r`, as the
 * base's sign picks, and a negative value has none. `none` when the requirement on the exponent fails: not an integer,
 * 0, or even with no sign.
 */
function root(v: Rat, k: Rat, sign: Sign | undefined): Inverted {
  if (!k.isInteger() || k.isZero()) return { kind: "none" };
  const n = k.num < 0n ? -k.num : k.num;
  const even = n % 2n === 0n;
  if (even && sign === undefined) return { kind: "none" };
  const target = k.num > 0n ? v : Rat.ONE.div(v);
  if (target === undefined || (even && target.sign() < 0)) return { kind: "inverse" };
  const num = exactRoot(target.num < 0n ? -target.num : target.num, n);
  const den = exactRoot(target.den, n);
  if (num === undefined || den === undefined) return { kind: "inverse" };
  const r = Rat.of(num, den);
  const negative = even ? sign === -1 : target.sign() < 0;
  return { kind: "value", value: negative ? r.neg() : r };
}

/**
 * The integer `n` with `cⁿ = v` (spec/levels.md, L5), or `inverse` when there is none. `none` when the requirement on
 * the base fails: it is not positive, or it is 1. The powers of `c`, reduced, have the product of their numerator and
 * their denominator growing with the exponent's magnitude, so the search ends once it passes `v`'s.
 */
function log(v: Rat, c: Rat): Inverted {
  if (c.sign() <= 0 || c.equals(Rat.ONE)) return { kind: "none" };
  if (v.sign() <= 0) return { kind: "inverse" };
  if (v.equals(Rat.ONE)) return { kind: "value", value: Rat.ZERO };
  // cⁿ is above 1 for a positive n exactly where c is: the sign of n, and the step, follow.
  const up = v.compare(Rat.ONE) > 0 === c.compare(Rat.ONE) > 0;
  const step = up ? c : (Rat.ONE.div(c) as Rat);
  const size = (x: Rat) => x.num * x.den;
  const limit = size(v);
  let x = Rat.ONE;
  for (let n = 1n; ; n++) {
    x = x.mul(step);
    if (x.equals(v)) return { kind: "value", value: Rat.of(up ? n : -n) };
    if (size(x) > limit) return { kind: "inverse" };
  }
}

/**
 * The natural `r` with `rⁿ = x`, for a natural `x` and a positive `n`, or `undefined` when `x` is not an `n`-th power.
 *
 * @example
 * ```ts
 * exactRoot(27n, 3n); // 3n
 * exactRoot(28n, 3n); // undefined
 * ```
 */
export function exactRoot(x: bigint, n: bigint): bigint | undefined {
  if (x < 2n || n === 1n) return x;
  // A root of 2 or more needs x ≥ 2ⁿ: n below x's bit length.
  const bits = BigInt(x.toString(2).length);
  if (n >= bits) return undefined;
  // Newton's method on integers, from above: r ← ((n − 1)·r + x / rⁿ⁻¹) / n, until it stops falling.
  let r = 1n << (bits / n + 1n);
  for (;;) {
    const next = ((n - 1n) * r + x / r ** (n - 1n)) / n;
    if (next >= r) break;
    r = next;
  }
  return r ** n === x ? r : undefined;
}

/**
 * The values the nodes on a way must take, from the top: `top`, the value the side must take, for the first step's
 * node, then each step's child's, the unknown's last. `operand` gives an other operand's value. It stops at the
 * first value there is none for: an operand with no value, or a requirement that fails.
 *
 * @example
 * ```ts
 * valuesDown(way, Rat.of(14n), (t) => ev.term(t)).map(String); // ["14", "12", "3"], for [$add, [$mul, h, 4], 2] = 14
 * ```
 */
export function valuesDown(way: Way, top: Rat, operand: (t: Term) => Rat | undefined): Rat[] {
  const values = [top];
  let v = top;
  for (const step of way.steps) {
    const args: Rat[] = [];
    for (const [j, a] of step.node.args.entries()) {
      const x = j === step.index ? v : operand(a);
      if (x === undefined) return values;
      args.push(x);
    }
    const next = invertStep(step.node.op, step.index, v, args, step.sign);
    if (next === undefined) return values;
    values.push(next);
    v = next;
  }
  return values;
}

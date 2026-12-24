/**
 * Triangular inversion (spec/levels.md, L1): the way down from an equation's side to the one unknown in it, the
 * value each node on the way must take, and the requirements each step puts on its operands.
 *
 * An equation **defines** an unknown when the unknown occurs in it once, counting through syms, every other
 * variable it reads is bound, and each operator on the way down from the side that holds it can be inverted for
 * it: `$add`, `$sub` and `$neg` always; `$mul` when every other factor is nonzero; `$ratio` with the unknown in the numerator when
 * the divisor is nonzero, and with the unknown in the divisor when the numerator is nonzero. With the unknown in the
 * divisor, the value the quotient must take must be nonzero too. {@link findWay} finds the way, {@link
 * stepRequirements} lists each step's requirements, and {@link invertStep} gives the value one step down.
 *
 * A {@link Way} goes through syms without stopping: a sym on the way takes the value of its definition, so each
 * {@link Step} is an operator, and its **child**, the next node that takes a value, is the next step's operator or
 * the unknown itself. Determine (determine.ts) decides each requirement at its binding time; instantiate and invoke
 * check the rest on values.
 *
 * @module
 */
import type { Path } from "./path.js";
import type { Rat } from "./rational.js";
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
}

/** The way down from an equation's side to its unknown. */
export interface Way {
  /** The steps, from the side's top to the unknown's parent. Empty when the side is the unknown, through syms. */
  readonly steps: readonly Step[];
}

/** A requirement that inverting one step puts on a value, beside the operator's own. */
export type StepRequirement =
  /** The operand at `index` must be nonzero: an other factor of `$mul`, or the numerator of `$ratio`. */
  | { readonly kind: "operand"; readonly index: number }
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
 * is one L1 inverts; `undefined` otherwise. The side must hold the variable exactly once ({@link occurrences}).
 * `time` gives a term's binding time, and `top` that of the value the side must take: the other side's.
 *
 * @example
 * ```ts
 * // With `accepts: {a: [[$add, [$mul, h, tile], 2]]}`:
 * findWay(system, system.accepts[0].dims[0], "h", (t) => times.term(t), "call")?.steps.map((s) => [s.node.op, s.index]);
 * // [["$add", 0], ["$mul", 0]]
 * ```
 */
export function findWay(
  system: Pick<System, "syms">,
  side: Term,
  name: string,
  time: (t: Term) => BindingTime,
  top: BindingTime,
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
    if (t.kind !== "op" || !INVERTIBLE.has(t.op)) return undefined;
    const index = t.args.findIndex((a) => occurrences(system, a, name) > 0);
    if (index < 0) return undefined;
    steps.push({ node: t, index, time: valueTime });
    for (const [j, a] of t.args.entries()) {
      if (j !== index) valueTime = laterTime(valueTime, time(a));
    }
    t = throughSyms(system, t.args[index] as Term);
  }
}

/**
 * The requirements of inverting a step, in the order of the operands they are on, the quotient last.
 *
 * @example
 * ```ts
 * stepRequirements({ node: productOf2HK, index: 1 }); // [$mul, 2, h, k], for h
 * // [{ kind: "operand", index: 0 }, { kind: "operand", index: 2 }]
 * stepRequirements({ node: quotientOf6Q, index: 1 }); // [$ratio, 6, q], for q
 * // [{ kind: "operand", index: 0 }, { kind: "quotient" }]
 * ```
 */
export function stepRequirements(step: Pick<Step, "node" | "index">): StepRequirement[] {
  const { node, index } = step;
  switch (node.op) {
    case "$mul":
      return node.args.flatMap((_, j) => (j === index ? [] : [{ kind: "operand", index: j } as const]));
    case "$ratio":
      return index === 0 ? [{ kind: "divisor", index: 1 }] : [{ kind: "operand", index: 0 }, { kind: "quotient" }];
    default:
      return [];
  }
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
export function invertStep(op: ArithOperator, index: number, v: Rat, args: readonly Rat[]): Rat | undefined {
  const r = invertBounded(op, index, v, args);
  return r.kind === "value" ? r.value : undefined;
}

/**
 * What inverting one step gives ({@link invertStep}), telling apart a requirement that fails (`none`) and a partial
 * result past the bound (`bound`, with the indices of the arguments it reads, `index` standing for `v`).
 */
export type Inverted =
  | { readonly kind: "value"; readonly value: Rat }
  | { readonly kind: "none" }
  | { readonly kind: "bound"; readonly reads: readonly number[] };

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
 * ```
 */
export function invertBounded(op: ArithOperator, index: number, v: Rat, args: readonly Rat[]): Inverted {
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
    const next = invertStep(step.node.op, step.index, v, args);
    if (next === undefined) return values;
    values.push(next);
    v = next;
  }
  return values;
}

/**
 * Values past the bound (spec/stages.md, resolve: Values past the bound): which nodes forward evaluation evaluates,
 * under which guards, and so where a value past the bound is a `bound` failure.
 *
 * The bound itself is `BOUND`, tested by `Rat.isBounded` (rational.ts), and every computed value meets it in `apply`
 * (evaluate.ts): a node past the bound has no value. This module lists the nodes whose bound is checked, each a
 * {@link BoundCheck} with the guards under which it is evaluated, so that each stage checks those of its binding
 * time: resolve the constant ones, instantiate the parameter-time ones, in term-path order with the implied rules.
 * Invoke meets the call-time ones as it evaluates them.
 *
 * Only operators are checked. A number was checked at read, and a parameter's or a given dim's value too; a sym is
 * never past the bound by itself, since its value is its definition's; an `if` takes the value of a branch, checked
 * as a node of its own.
 *
 * @module
 */
import type { BindingTimes } from "./evaluate.js";
import { compareText, type Path } from "./path.js";
import { negateRelation } from "./syntax.js";
import type { BindingTime, Rel, System, Term } from "./system.js";
import { laterTime } from "./system.js";

/** A node whose value is checked against the bound, with the guards under which forward evaluation evaluates it. */
export interface BoundCheck {
  /** The node's term path: where a failure is reported. */
  readonly at: Path;
  /** The node: an operator. */
  readonly node: Term;
  /** The guards it is evaluated under, outermost first. */
  readonly guards: readonly Rel[];
}

/** The parts of a system whose nodes take values. */
export type BoundSource = Pick<System, "syms" | "rules" | "requires" | "accepts" | "yields">;

function walk(t: Term, guards: readonly Rel[], out: BoundCheck[]): void {
  if (t.kind === "op") {
    out.push({ at: t.at, node: t, guards });
    for (const a of t.args) walk(a, guards, out);
  } else if (t.kind === "if") {
    walk(t.cond.lhs, guards, out);
    walk(t.cond.rhs, guards, out);
    walk(t.then, [...guards, t.cond], out);
    walk(t.else, [...guards, { ...t.cond, rel: negateRelation(t.cond.rel) }], out);
  }
}

/**
 * Every node of a system whose value is checked against the bound, in term-path order: the operators of the syms'
 * definitions, of the rules, of the declared requirements (under their `when`s, each under the ones before it), and
 * of the dims, each under the guards of the `if`s it is in.
 *
 * @example
 * ```ts
 * boundChecks(system).map((b) => b.at); // ["contract.accepts.a[1]", "contract.accepts.a[1]/1", …]
 * ```
 */
export function boundChecks(system: BoundSource): BoundCheck[] {
  const out: BoundCheck[] = [];
  for (const s of system.syms) walk(s.def, [], out);
  for (const r of system.rules) {
    walk(r.rel.lhs, [], out);
    walk(r.rel.rhs, [], out);
  }
  for (const q of system.requires) {
    q.when.forEach((w, i) => {
      walk(w.lhs, q.when.slice(0, i), out);
      walk(w.rhs, q.when.slice(0, i), out);
    });
    walk(q.term, q.when, out);
  }
  for (const s of [...system.accepts, ...system.yields]) for (const d of s.dims) walk(d, [], out);
  return out.sort((a, b) => compareText(a.at, b.at));
}

/** A check's binding time: the latest of its node's and its guards' (spec/stages.md, Values past the bound). */
export function boundTime(check: BoundCheck, times: BindingTimes): BindingTime {
  return check.guards.reduce<BindingTime>((acc, g) => laterTime(acc, times.rel(g)), times.term(check.node));
}

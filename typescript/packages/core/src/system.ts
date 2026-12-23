/**
 * The purified system (spec/stages.md, resolve): what resolve gives, and every later stage reads.
 *
 * Every written sub-expression is a node of the system, a {@link Term}, identified by its term path: that is its
 * implicit `$n` sym, in this implementation's numbering. Names are resolved to what they refer to, `if`'s short
 * forms are written out, and relations stand only where a relation may. The dims, the `let` definitions and the
 * equality rules are the system's equations; the memberships and the operators' {@link Requirement}s are its
 * checks.
 *
 * @module
 */
import type { Membership } from "./membership.js";
import type { Path } from "./path.js";
import type { Rat } from "./rational.js";
import type { Relation, ValueOperator } from "./syntax.js";

/** A value operator other than `if`, which has a relation for its first argument. */
export type ArithOperator = Exclude<ValueOperator, "if">;

/** A node of the purified system: a written term, resolved, at its term path. */
export type Term =
  | { readonly kind: "const"; readonly value: Rat; readonly at: Path }
  | { readonly kind: "param"; readonly name: string; readonly at: Path }
  | { readonly kind: "var"; readonly name: string; readonly at: Path }
  | { readonly kind: "sym"; readonly name: string; readonly at: Path }
  | { readonly kind: "op"; readonly op: ArithOperator; readonly args: readonly Term[]; readonly at: Path }
  | {
      readonly kind: "if";
      readonly cond: Rel;
      readonly then: Term;
      readonly else: Term;
      readonly at: Path;
    };

/** A relation between two terms: a rule, a guard, or an `if`'s condition. */
export interface Rel {
  /** The relation. */
  readonly rel: Relation;
  /** Its left side. */
  readonly lhs: Term;
  /** Its right side. */
  readonly rhs: Term;
  /** Its term path. */
  readonly at: Path;
}

/** The earliest point at which a node's value is known (spec/stages.md, Binding times). */
export type BindingTime = "constant" | "parameter" | "call";

/** The later of two binding times. */
export function laterTime(a: BindingTime, b: BindingTime): BindingTime {
  const rank = { constant: 0, parameter: 1, call: 2 } as const;
  return rank[a] >= rank[b] ? a : b;
}

/** A parameter: bound by instantiation. */
export interface ParamDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** Its membership. */
  readonly membership: Membership;
}

/** A `for_some` variable. */
export interface VarDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** Its membership. */
  readonly membership: Membership;
  /** Whether it is latent: only its existence is asserted. */
  readonly latent: boolean;
}

/** A `let` sym. */
export interface SymDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** Its definition. */
  readonly def: Term;
  /** Its declared membership, if any. */
  readonly membership: Membership | undefined;
}

/** A written rule. */
export interface RuleDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** The relation that must hold. */
  readonly rel: Rel;
}

/** A declared requirement (`requires`). */
export interface RequiresDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** The term that must be in the membership. */
  readonly term: Term;
  /** Its guards, in order. */
  readonly when: readonly Rel[];
  /** The membership. */
  readonly membership: Membership;
}

/** An accepted or a yielded shape. */
export interface ShapeDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** Its dims, each at its dim's path. */
  readonly dims: readonly Term[];
}

/**
 * A requirement (spec/stages.md, resolve): an operand that must be in a membership wherever its guards hold. It
 * is an operator's requirement on an operand, a sym's declared membership, or a yielded dim's `int_ge_1`.
 */
export interface Requirement {
  /** The operand's term path; for a sym's membership, its `let` entry; for a yielded dim, the dim. */
  readonly at: Path;
  /** The operand: the term whose value must be in the membership. */
  readonly operand: Term;
  /** The membership. */
  readonly membership: Membership;
  /** Its guards, outermost first, with those decided over constants left out. */
  readonly guards: readonly Rel[];
}

/** The purified system of a valid contract. */
export interface System {
  /** The parameters, in the order written. */
  readonly params: readonly ParamDecl[];
  /** The variables, in the order written. */
  readonly variables: readonly VarDecl[];
  /** The syms, in the order written. */
  readonly syms: readonly SymDecl[];
  /** The written rules that read a parameter or a variable, in the order written: resolve checks the others. */
  readonly rules: readonly RuleDecl[];
  /**
   * The declared requirements that read a parameter or a variable, in their term or a guard, in the order written:
   * resolve checks the others.
   */
  readonly requires: readonly RequiresDecl[];
  /** The accepted shapes. */
  readonly accepts: readonly ShapeDecl[];
  /** The yielded shapes. */
  readonly yields: readonly ShapeDecl[];
  /** The implied rules: requirements over parameters, checked at instantiate, ordered by `at`. */
  readonly implied: readonly Requirement[];
  /** The call requirements: requirements over call-time values, checked at invoke, ordered by `at`. */
  readonly call: readonly Requirement[];
}

/**
 * Prints a term in the result's form, `if` written out long.
 *
 * @example
 * ```ts
 * printTerm({ kind: "op", op: "*", args: [{ kind: "const", value: Rat.of(2n), at: "" }, { kind: "param", name: "pad", at: "" }], at: "" });
 * // "(* 2 pad)"
 * ```
 */
export function printTerm(t: Term): string {
  switch (t.kind) {
    case "const":
      return t.value.toString();
    case "param":
    case "var":
    case "sym":
      return t.name;
    case "op":
      return `(${[t.op, ...t.args.map(printTerm)].join(" ")})`;
    case "if":
      return `(if ${printRel(t.cond)} ${printTerm(t.then)} ${printTerm(t.else)})`;
  }
}

/** Prints a relation in the result's form: `(< (* 2 pad) 3/2)`. */
export function printRel(r: Rel): string {
  return `(${r.rel} ${printTerm(r.lhs)} ${printTerm(r.rhs)})`;
}

/**
 * Visits every term under `t`, `t` included, conditions' sides too: a sym's name is visited, not its definition.
 */
export function eachTerm(t: Term, f: (t: Term) => void): void {
  f(t);
  if (t.kind === "op") for (const a of t.args) eachTerm(a, f);
  if (t.kind === "if") {
    eachTerm(t.cond.lhs, f);
    eachTerm(t.cond.rhs, f);
    eachTerm(t.then, f);
    eachTerm(t.else, f);
  }
}

/**
 * The variables a term reads, directly or through syms.
 *
 * @example
 * ```ts
 * readsVariables(system, rule.rel.rhs); // Set { "n" }, for `(= w twice_n)` with `twice_n: (* 2 n)`
 * ```
 */
export function readsVariables(system: Pick<System, "syms">, t: Term, out = new Set<string>()): Set<string> {
  switch (t.kind) {
    case "var":
      out.add(t.name);
      break;
    case "sym": {
      const decl = system.syms.find((s) => s.name === t.name);
      if (decl !== undefined) readsVariables(system, decl.def, out);
      break;
    }
    case "op":
      for (const a of t.args) readsVariables(system, a, out);
      break;
    case "if":
      readsRelVariables(system, t.cond, out);
      readsVariables(system, t.then, out);
      readsVariables(system, t.else, out);
      break;
    case "const":
    case "param":
      break;
  }
  return out;
}

/** The variables a relation reads, directly or through syms. */
export function readsRelVariables(system: Pick<System, "syms">, r: Rel, out = new Set<string>()): Set<string> {
  readsVariables(system, r.lhs, out);
  readsVariables(system, r.rhs, out);
  return out;
}

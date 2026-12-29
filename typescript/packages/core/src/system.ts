/**
 * The purified system (spec/stages.md, resolve): what resolve gives, and every later stage reads.
 *
 * Every written sub-expression is a node of the system, a {@link Term}, identified by its term path: that is its
 * implicit `$n` sym, in this implementation's numbering. Names are resolved to what they refer to, `$if`'s short
 * forms are written out, and relations stand only where a relation may. The dims, the `let` definitions and the
 * equality rules are the system's equations; the memberships and the operators' {@link Requirement}s are its
 * checks.
 *
 * @module
 */
import type { Membership } from "./membership.js";
import type { Path } from "./path.js";
import { Rat } from "./rational.js";
import type { ResultData } from "./result.js";
import type { Relation, ValueOperator } from "./syntax.js";

/** A value operator other than `$if`, which has a relation for its first argument. */
export type ArithOperator = Exclude<ValueOperator, "$if">;

/** An operator applied: a compound term. */
export interface OpTerm {
  /** What it is: an operator applied. */
  readonly kind: "op";
  /** The operator. */
  readonly op: ArithOperator;
  /** Its operands, in order. */
  readonly args: readonly Term[];
  /** Its term path. */
  readonly at: Path;
}

/** Which unknown of an opened division a term of it reads (spec/levels.md, L3). */
export type DivisionPart = "quotient" | "remainder";

/**
 * A node of the purified system: a written term, resolved, at its term path.
 *
 * A `part` is found only in an opened system (divisions.ts), never in what resolve gives: a term of an opened
 * division, which reads its division's quotient or remainder rather than its dividend (spec/levels.md, L3). A
 * `$div` or a `$floor` is the quotient, a `$mod` the remainder, and a `$ceil` the quotient negated. A part with no
 * written term is one the division's defining equation reads, written nowhere.
 */
export type Term =
  | { readonly kind: "const"; readonly value: Rat; readonly at: Path }
  | { readonly kind: "param"; readonly name: string; readonly at: Path }
  | { readonly kind: "var"; readonly name: string; readonly at: Path }
  | { readonly kind: "sym"; readonly name: string; readonly at: Path }
  | OpTerm
  | {
      readonly kind: "if";
      readonly cond: Rel;
      readonly then: Term;
      readonly else: Term;
      readonly at: Path;
    }
  | {
      readonly kind: "part";
      readonly part: DivisionPart;
      readonly division: Path;
      readonly written: OpTerm | undefined;
      readonly at: Path;
    };

/** A term of an opened division, or an unknown its defining equation reads: see {@link Term}. */
export type PartTerm = Extract<Term, { kind: "part" }>;

/**
 * The key an opened division's quotient or remainder goes by among the unknowns, beside the variables, which go by
 * their names: its part and its division's path, which no name can be.
 *
 * @example
 * ```ts
 * partKey("quotient", "accepts.a[0]"); // "quotient accepts.a[0]"
 * ```
 */
export function partKey(part: DivisionPart, division: Path): string {
  return `${part} ${division}`;
}

/** The sign a part's value takes its unknown with: -1 for a `$ceil`, the quotient negated; 1 for any other. */
export function partSign(t: PartTerm): 1 | -1 {
  return t.written?.op === "$ceil" ? -1 : 1;
}

/** A relation between two terms: a rule, a guard, or an `$if`'s condition. */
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

/**
 * Whether a `for_some` variable's value is given back to the caller (spec/format.md, `witness`): a **public**
 * variable's value is in every accepted invocation's witness; an **internal** variable's never is, even by name.
 *
 * @example
 * ```ts
 * const w: WitnessState = "internal";
 * ```
 */
export type WitnessState = "public" | "internal";

/**
 * Whether a word is a {@link WitnessState}.
 *
 * @example
 * ```ts
 * isWitnessState("internal"); // true
 * isWitnessState("hidden"); // false
 * ```
 */
export function isWitnessState(word: string): word is WitnessState {
  return word === "public" || word === "internal";
}

/** A `for_some` variable. */
export interface VarDecl {
  /** Its name. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** Its membership. */
  readonly membership: Membership;
  /**
   * Whether it is public or internal, written or by default: public when named in a dim of `accepts` or `yields`.
   * An internal variable is bound by the rounds where they can, and is never in a witness.
   */
  readonly witness: WitnessState;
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
 * A term as a result writes it ([Writing an expression](spec/format.md)): a constant as a number, a parameter, a
 * variable or a sym by its name, an operator applied as a list headed by the operator, and `$if` written out long. A
 * part writes as its written term, and one written nowhere as the system file names it, `{quotient: P}` or
 * `{remainder: P}`.
 *
 * @example
 * ```ts
 * termData({ kind: "op", op: "$mul", args: [{ kind: "const", value: Rat.of(2n), at: "" }, { kind: "param", name: "pad", at: "" }], at: "" });
 * // ["$mul", 2, "pad"], the 2 a Rat
 * ```
 */
export function termData(t: Term): ResultData {
  switch (t.kind) {
    case "const":
      return t.value;
    case "param":
    case "var":
    case "sym":
      return t.name;
    case "op":
      return [t.op, ...t.args.map(termData)];
    case "if":
      return ["$if", relData(t.cond), termData(t.then), termData(t.else)];
    case "part":
      return t.written === undefined ? { [t.part]: t.division } : termData(t.written);
  }
}

/** A relation as a result writes it: `[$lt, [$mul, 2, pad], "3/2"]`, as {@link termData}. */
export function relData(r: Rel): ResultData {
  return [r.rel, termData(r.lhs), termData(r.rhs)];
}

/**
 * A term's text: {@link termData} in YAML flow style, numbers unquoted. Two terms written the same have the same
 * text, so it serves as a term's key, and it is how messages show a term.
 *
 * @example
 * ```ts
 * printTerm({ kind: "op", op: "$mul", args: [{ kind: "const", value: Rat.of(2n), at: "" }, { kind: "param", name: "pad", at: "" }], at: "" });
 * // "[$mul, 2, pad]"
 * ```
 */
export function printTerm(t: Term): string {
  return flowText(termData(t));
}

/** A relation's text, as {@link printTerm}'s: `[$lt, [$mul, 2, pad], 3/2]`. */
export function printRel(r: Rel): string {
  return flowText(relData(r));
}

function flowText(d: ResultData): string {
  if (Array.isArray(d)) return `[${d.map(flowText).join(", ")}]`;
  if (typeof d === "object" && !(d instanceof Rat)) {
    return `{${Object.entries(d)
      .map(([k, v]) => `${k}: ${flowText(v)}`)
      .join(", ")}}`;
  }
  return d.toString();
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
 * The variables a term reads, directly or through syms. In an opened system (divisions.ts), a part reads its
 * quotient or remainder, by {@link partKey}, and not its dividend: these are the unknowns a term reads.
 *
 * @example
 * ```ts
 * readsVariables(system, rule.rel.rhs); // Set { "n" }, for `[$eq, w, twice_n]` with `twice_n: [$mul, 2, n]`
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
    case "part":
      out.add(partKey(t.part, t.division));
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

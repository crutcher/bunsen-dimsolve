/**
 * Stage 3, determine (spec/stages.md): the reference determination at L0 to L5, or why there is none.
 *
 * **L0** binds a variable only by a direct read or by an equality rule (spec/levels.md, L0), in rounds: round 0
 * reads each variable from the first accepted dim, in path order, that is the variable alone; each later round binds
 * each variable still unbound from the first equality rule, in path order, that has it alone on one side and reads,
 * on the other, only constants, parameters and variables bound in earlier rounds.
 *
 * **L1** adds triangular inversion (spec/levels.md, L1; invert.ts), lowest level first: L0's rounds run until a
 * round binds nothing; then one round of inversion binds each variable still unbound that some equation defines
 * from the variables bound so far, from the first such equation in path order; then L0's rounds again, until a
 * round of inversion binds nothing. A round that binds nothing takes no number. Each "nonzero" that an inversion
 * needs is decided at its binding time: of a constant, a zero means the equation never defines the unknown; of a
 * parameter, it is a **determinacy condition**, which the template publishes and instantiate checks; at a call,
 * invoke checks it. The value a quotient must take, with the unknown in its divisor, is decided with its numerator's,
 * at the later of the two binding times: both constant, a zero means the equation never defines the unknown; both
 * known at instantiate, it is a vacuity check there; otherwise invoke checks it, since `0 / h` is 0 for every `h`.
 *
 * **L2** adds blocks of affine equations, solved together (spec/levels.md, L2; affine.ts, elimination.ts). When a
 * round of inversion binds nothing, a **round of blocks** takes the affine equations that define nothing, in path
 * order, and keeps each that raises their rank over their coefficients as symbols: the first basis. The blocks of
 * the well-determined part of its Dulmage–Mendelsohn decomposition (matching.ts), with an edge wherever a
 * coefficient is not zero, that read among the unbound variables only their own, bind them. Then L0's rounds run
 * again. A block whose coefficients read a parameter, and no bound variable, and whose determinant is not a nonzero
 * constant, gives a **block condition**, which instantiate checks; one whose coefficients read a bound variable is
 * checked at the call.
 *
 * Determine works on the opened system (divisions.ts), in which each term of an opened division reads its quotient
 * or its remainder, keyed among the unknowns beside the variables. At every level, an opened division whose dividend
 * is bound, and whose quotient and remainder are not, is **bound with its dividend**, in the same round: they are
 * computed forward, and its defining equation holds. An equation that reads a quotient or a remainder not yet bound
 * defines nothing.
 *
 * **L3** solves for the quotients and remainders too (spec/levels.md, L3). When a round of blocks over the variables
 * binds nothing, they join the unknowns, and the defining equations, `e = c·k + m`, join the equations; the rounds go
 * on, L0's, inversion and blocks, until a round of blocks binds nothing again. L0's rounds bind only a variable alone
 * on one side, so a quotient or a remainder is bound by inversion or in a block.
 *
 * **L4** splits piecewise terms into cases (spec/levels.md, L4). Nothing is inverted through a `$min`, a `$max`, an
 * `$abs` or an `$if` over an unknown not yet bound. When L3's rounds bind nothing more, and the unknowns left have no
 * under-determined part, the first piecewise term in path order that reads an unknown not yet bound, and that an
 * equation defining nothing reads, is **split**: there is a {@link DeterminedCase} for each of its {@link pieces}, in
 * which the term is that piece ({@link replaceInSystem}), and the piece's guards are checks. The under-determined part
 * that decides holds the public variables, and the quotients and remainders, never an internal variable. A piece
 * with a guard false of constants is dropped, with its case, and a guard true of constants is left out of its
 * piece's guards. When one piece is left, the term is that piece, and no split is made: no case has a choice from
 * it. In each case the rounds go on from the bindings made so far, and split again when they are stuck, so the cases
 * form a tree, in **case order**: by their {@link Choice}s, each split's pieces in order. A determinacy condition or a
 * block condition made after a split has its case's guards so far as its `when`, and the determination publishes
 * each once for each `when`. A case left with an under-determined part is beyond profile,
 * needing `propagate`; one left with unknowns unbound, no under-determined part and nothing to split, as at L3.
 *
 * **L5** inverts `$pow` too, in L1's round (spec/levels.md, L5; invert.ts): by an exact root, with the unknown in the
 * base, and by an exact log, with the unknown in the exponent. Each requirement of the step is decided as L1's are:
 * of a constant, one that fails means the equation never defines the unknown; of a parameter, it is a determinacy
 * condition, with its membership; at a call, invoke checks it. So an even root whose base's sign isn't known never
 * comes from a constant exponent.
 *
 * Every accepted dim, equality rule and defining equation that binds nothing is a check.
 *
 * A level cuts only the determination (spec/levels.md, What a level cuts): every operator and relation is evaluated
 * forward wherever what it reads is bound. When the rounds leave variables unbound, and an equation that defines
 * none reads one through a term above the level, the contract is beyond profile, needing that term's level. Else
 * the Dulmage–Mendelsohn decomposition decides: a nonempty under-determined part is `undetermined`, with its
 * variables free; with none, the contract is beyond profile. At L1 its rows are the equations that define none, with
 * an edge wherever one reads an unbound variable; at L2 they are the first basis, with an edge wherever a coefficient
 * is not zero, and the equations that define none and are not affine, with an edge wherever one reads an unbound
 * variable. At L3 its columns hold the quotients and remainders not bound, and its rows the defining equations: an
 * under-determined part that holds one leaves a stride family, beyond profile, needing `propagate`. Below L3 a
 * defining equation is never a row. L0 can't tell the two apart: it is beyond profile, needing L1.
 *
 * An internal variable is an unknown as a public one is, and the rounds bind it where they can. Without the
 * `latent` extension, one they leave unbound makes the contract beyond profile, needing `latent`, decided after the
 * check for a term above the level and before the under-determined part (spec/levels.md, `latent`). So the
 * under-determined part, and `free`, hold only public variables.
 *
 * **`latent`** decides the internal variables the rounds leave unbound. In a case whose rounds bind nothing more,
 * after every split its level performs, a node over internal variables is **sealed** ({@link Seal}): a sym or a term
 * that reads, among the unknowns not bound, only internal variables, and that an equation defining nothing has alone
 * on one side, with no unknown not bound on the other. The first such equation in path order seals its node, in a
 * round of its own, and the rounds go on. In the case's system the node then reads a sym of its own, `$sealed:` and
 * its path, defined by the other side, or, for an accepted dim, by a variable bound from the given value: what reads
 * the node reads that value, and its definition is not evaluated. When nothing more is sealed, the under-determined
 * part and beyond profile consider only the public variables, and the quotients and remainders; then
 * **non-escape**: an equation, a check or a yielded dim that reads an internal variable left unbound other than
 * through a sealed node makes the contract `undetermined`, with that variable free. Last, each sealed node's
 * **existence condition** (latent.ts), a membership at its path, which its sym holds: a sealed product, shared or not,
 * or a sealed affine node whose condition is decided; any other makes the contract beyond profile, at the first such
 * node in path order. Each existence condition is an implied rule where its value is known at instantiate, and
 * otherwise a call requirement ({@link ExistenceCondition}).
 *
 * @module
 */

import { affineForm, linearize, numeric, Symbolic } from "./affine.js";
import {
  compareUnknowns,
  isVariableKey,
  type OpenedDivision,
  type OpenedSystem,
  openSystem,
  unknownOf,
} from "./divisions.js";
import { basis, determinant } from "./elimination.js";
import { BindingTimes, CONSTANTS_ONLY, Evaluator } from "./evaluate.js";
import {
  findWay,
  INVERTIBLE,
  INVERTIBLE_L5,
  occurrences,
  requirementAt,
  requirementMembership,
  stepRequirements,
  valuesDown,
  type Way,
} from "./invert.js";
import { type AffineTerm, affineExistence, productExistence, shareable } from "./latent.js";
import { decompose, underDetermined } from "./matching.js";
import type { Membership } from "./membership.js";
import { compareText, itemPath, type Path } from "./path.js";
import { type Poly, RatFunc } from "./poly.js";
import { LEVELS, type Level, levelRank, type Profile } from "./profile.js";
import { Rat } from "./rational.js";
import { negateRelation, operatorLevel, type Relation } from "./syntax.js";
import {
  type ArithOperator,
  type BindingTime,
  printRel,
  printTerm,
  type Rel,
  type Requirement,
  readsRelVariables,
  readsVariables,
  type SymDecl,
  type System,
  type Term,
  type VarDecl,
} from "./system.js";

/**
 * An equation of the system: an accepted dim, whose given value equals its expression; an equality rule; or an
 * opened division's defining equation, `e = c·k + m` (spec/levels.md, L3).
 */
export type Equation =
  | {
      readonly kind: "dim";
      /** The dim's path. */
      readonly at: Path;
      /** The shape's name. */
      readonly shape: string;
      /** The dim's index. */
      readonly index: number;
      /** The dim's expression. */
      readonly expr: Term;
    }
  | {
      readonly kind: "rule";
      /** The rule's path. */
      readonly at: Path;
      /** The rule's name. */
      readonly name: string;
      /** Its left side. */
      readonly lhs: Term;
      /** Its right side. */
      readonly rhs: Term;
    }
  | {
      readonly kind: "division";
      /** The defining equation's path: its division's first term's first argument. */
      readonly at: Path;
      /** The division. */
      readonly division: OpenedDivision;
      /** Its left side: the dividend. */
      readonly lhs: Term;
      /** Its right side: `c·k + m`. */
      readonly rhs: Term;
    };

/** What gives the value a binding's side must take: an accepted dim's given value, or a rule's other side. */
export type Source =
  | {
      readonly kind: "given";
      /** The shape's name. */
      readonly shape: string;
      /** The dim's index. */
      readonly index: number;
      /** The dim's path. */
      readonly at: Path;
    }
  | {
      readonly kind: "term";
      /** The rule's other side. */
      readonly term: Term;
    };

/**
 * How an unknown is bound: from an equation, by the way down from the side that holds it (invert.ts). A direct read,
 * or an equality rule with the variable alone on one side, has a way with no steps.
 */
export interface Binding {
  /** The unknown bound: a variable's name, or a quotient's or a remainder's key (divisions.ts, {@link unknownKey}). */
  readonly unknown: string;
  /** The round that binds it: round 0 is the direct reads. */
  readonly round: number;
  /** The defining equation's path. */
  readonly at: Path;
  /** The defining equation. */
  readonly equation: Equation;
  /** The value the side holding the unknown must take. */
  readonly source: Source;
  /** The way down from that side to the unknown. */
  readonly way: Way;
  /** The determinacy conditions the inversion needs: the requirements over parameters, ordered by `at`. */
  readonly conditions: readonly Requirement[];
}

/**
 * A block (spec/levels.md, L2): affine equations that bind their unknowns together, by elimination. Its
 * coefficients, as symbols, are nonsingular.
 */
export interface Block {
  /** Its equations, in path order. */
  readonly equations: readonly Equation[];
  /**
   * The unknowns it binds, by key: variables by name, then quotients and remainders by their division's path
   * ({@link compareUnknowns}).
   */
  readonly unknowns: readonly string[];
  /** The round that binds it. */
  readonly round: number;
  /**
   * The unknowns unbound when its round began, by key: its equations are affine in them, and read, among them, only
   * its unknowns.
   */
  readonly scope: readonly string[];
  /** The stage of its determinant, as a rational function: when whether it is singular is decided. */
  readonly time: BindingTime;
  /**
   * Whether it is a block condition, which determine publishes and instantiate checks: its determinant's stage is
   * `parameter`, so the determinant is not a constant.
   */
  readonly condition: boolean;
  /** Its determinant's numerator in lowest terms: it is singular, for given values, exactly where this is 0. */
  readonly numerator: Poly;
  /** The term each symbol of {@link Block.numerator} stands for. */
  readonly symbols: ReadonlyMap<string, Term>;
  /**
   * The guards of the splits made before it, in split order (spec/levels.md, L4): its block condition's `when`.
   * Empty for a block bound before any split.
   */
  readonly when: readonly Rel[];
}

/** One split's choice (spec/levels.md, L4): the piecewise term split, by its path, and the piece taken. */
export interface Choice {
  /** The piecewise term's path. */
  readonly term: Path;
  /** The piece's index, in the order of {@link pieces}. */
  readonly piece: number;
}

/**
 * A guard of a case (spec/levels.md, L4): a relation of a piece chosen, which holds wherever the piecewise term is
 * that piece. It is a check of its case, and a false one is reported as `rule` at its piecewise term, with no value.
 */
export interface Guard {
  /** The relation, as the split wrote it: what the case's `when` gives. */
  readonly rel: Rel;
  /** The relation over its case's system, each split term its piece: what instantiate and invoke evaluate. */
  readonly check: Rel;
  /** The path of the piecewise term whose split gave it. */
  readonly term: Path;
  /** Its binding time over its case's system: a guard over parameters is decided at instantiate. */
  readonly time: BindingTime;
}

/**
 * A node sealed over internal variables (spec/levels.md, `latent`): a sym or a term that reads, among the unknowns not
 * bound, only internal variables, bound by the equation that has it alone on one side. In its case's system it reads
 * the sym {@link Seal.sym}, defined by the equation's other side, or, for an accepted dim, by a variable bound from
 * the given value ({@link Seal.given}). That sym holds the node's existence condition as its membership.
 */
export interface Seal {
  /** The node: a sym, by its name, or a term, by its path. */
  readonly node: { readonly kind: "sym"; readonly name: string } | { readonly kind: "term"; readonly at: Path };
  /** The node's path: a sym's `let` entry, or the term's path. Its existence condition is at it. */
  readonly path: Path;
  /** The node as written, an operand: what the cover rule compares, and what its condition is about. */
  readonly operand: Term;
  /** The path of the equation that sealed it. */
  readonly at: Path;
  /** The round that sealed it. */
  readonly round: number;
  /** The name of the sym that stands for its value in its case's system: `$sealed:` and its path. */
  readonly sym: string;
  /** For a node an accepted dim seals, the binding of the variable that takes the given value; else `undefined`. */
  readonly given: Binding | undefined;
  /** The binding time of its value: its sealing side's. */
  readonly time: BindingTime;
}

/**
 * A sealed node's existence condition (spec/levels.md, `latent`; spec/stages.md, The complete template): a requirement
 * at its path, with no guards, that its value be in the membership its internal variables can reach. It is an implied
 * rule where its value is known at instantiate, `time` constant or parameter, and a call requirement otherwise.
 */
export interface ExistenceCondition {
  /** The requirement: at the node's path, on the node as written, with no guards. */
  readonly requirement: Requirement;
  /** The binding time of the node's value. */
  readonly time: BindingTime;
  /** The system of the first case, in case order, that seals the node: where {@link ExistenceCondition.value} is read. */
  readonly system: OpenedSystem;
  /** The term for the node's value in {@link ExistenceCondition.system}: its sealed sym. */
  readonly value: Term;
}

/**
 * One case of the reference determination (spec/format.md, The reference determination): each unknown's binding and
 * each block in round order, the divisions bound with their dividends, and the equations that define nothing, over
 * the case's opened system, in which each piecewise term it split is the piece it chose. Below L4, and at L4 when
 * nothing is split, the one case has no choices and no guards.
 */
export interface DeterminedCase {
  /** The opened system its equations, bindings and blocks are over: each split term is its chosen piece. */
  readonly opened: OpenedSystem;
  /** The pieces chosen on the way to it, in split order. */
  readonly choices: readonly Choice[];
  /** Its guards, in split order: those true of constants are left out. */
  readonly guards: readonly Guard[];
  /** Each unknown's binding, by round, then by path. */
  readonly bindings: readonly Binding[];
  /** Each block, by round, then by its first equation's path. */
  readonly blocks: readonly Block[];
  /**
   * The paths of the opened divisions bound with their dividends, sorted: their quotients and remainders are computed
   * forward, and their defining equations hold.
   */
  readonly forward: readonly Path[];
  /** With `latent`, each node sealed in it, by round, then by the sealing equation's path. */
  readonly sealed: readonly Seal[];
  /**
   * The paths of the equations that define nothing, sorted: accepted dims, equality rules, and the defining equations
   * of opened divisions.
   */
  readonly checks: readonly Path[];
}

/**
 * The reference determination of a solvable contract (spec/format.md, The determination's outcome): its cases, in
 * case order, and the determinacy conditions it publishes. Its equations and ways are over each case's opened system
 * (divisions.ts).
 */
export interface ReferenceDetermination {
  /** Its cases, in case order: one, unless a piecewise term is split (L4). */
  readonly cases: readonly [DeterminedCase, ...DeterminedCase[]];
  /**
   * The determinacy conditions of every binding, requirements, not block conditions: each once for each `when`, its
   * guards, ordered by `at`, and then in case order.
   */
  readonly conditions: readonly Requirement[];
  /** The block conditions of every case, each once for each `when`, in case order. */
  readonly blockConditions: readonly Block[];
  /**
   * With `latent`, the existence conditions of every case's sealed nodes, each once for each node and membership,
   * ordered by `at`, and then in case order.
   */
  readonly existence: readonly ExistenceCondition[];
}

/**
 * Whether a term is a piecewise term (spec/levels.md, L4): a `$min`, a `$max`, an `$abs` or an `$if`.
 *
 * @example
 * ```ts
 * isPiecewise(dim); // true, for [$abs, [$sub, w, 4]]; false for [$add, w, 4]
 * ```
 */
export function isPiecewise(t: Term): boolean {
  return t.kind === "if" || (t.kind === "op" && (t.op === "$min" || t.op === "$max" || t.op === "$abs"));
}

/** A piece of a piecewise term: the term it is, and the guards under which it is. */
export interface Piece {
  /** The term the piecewise term is, in this piece. */
  readonly term: Term;
  /** The relations under which it is this piece, at the piecewise term's path. */
  readonly guards: readonly Rel[];
}

/**
 * A piecewise term's pieces, in case order (spec/levels.md, L4): an `$if`'s then branch under its condition, and its
 * else branch under the condition negated; a `$min`'s argument `eᵢ` where it is less than each argument before it and
 * no greater than each after it, and a `$max`'s likewise, with greater for less; an `$abs`'s argument where it is at
 * least 0, and its negation, at the `$abs`'s path, where it is less. Any other term has none.
 *
 * @example
 * ```ts
 * pieces(absTerm).map((p) => p.guards.map(printRel)); // [["[$ge, [$sub, w, 4], 0]"], ["[$lt, [$sub, w, 4], 0]"]]
 * ```
 */
export function pieces(t: Term): Piece[] {
  if (t.kind === "if") {
    return [
      { term: t.then, guards: [t.cond] },
      { term: t.else, guards: [{ ...t.cond, rel: negateRelation(t.cond.rel) }] },
    ];
  }
  if (t.kind !== "op") return [];
  const rel = (r: Relation, lhs: Term, rhs: Term): Rel => ({ rel: r, lhs, rhs, at: t.at });
  switch (t.op) {
    case "$abs": {
      const e = t.args[0] as Term;
      const zero: Term = { kind: "const", value: Rat.ZERO, at: `${t.at}#zero` };
      return [
        { term: e, guards: [rel("$ge", e, zero)] },
        { term: { kind: "op", op: "$neg", args: [e], at: t.at }, guards: [rel("$lt", e, zero)] },
      ];
    }
    case "$min":
    case "$max": {
      const [strict, loose]: [Relation, Relation] = t.op === "$min" ? ["$lt", "$le"] : ["$gt", "$ge"];
      return t.args.map((e, i) => ({
        term: e,
        guards: t.args.flatMap((f, j) => (j === i ? [] : [rel(j < i ? strict : loose, e, f)])),
      }));
    }
    default:
      return [];
  }
}

/**
 * A term with the piecewise term at `at` replaced by `by`, one of its pieces: the term a case reads (spec/levels.md,
 * L4). Every other node keeps its path.
 *
 * @example
 * ```ts
 * printTerm(replaceTerm(dim, "accepts.x[0]", pieces(dim)[1].term)); // "[$neg, [$sub, w, 4]]", for [$abs, [$sub, w, 4]]
 * ```
 */
export function replaceTerm(t: Term, at: Path, by: Term): Term {
  if (t.at === at && isPiecewise(t)) return by;
  switch (t.kind) {
    case "op":
      return { ...t, args: t.args.map((a) => replaceTerm(a, at, by)) };
    case "if": {
      const then = replaceTerm(t.then, at, by);
      return { kind: "if", cond: replaceRel(t.cond, at, by), then, else: replaceTerm(t.else, at, by), at: t.at };
    }
    case "part":
      return t.written === undefined
        ? t
        : { ...t, written: { ...t.written, args: t.written.args.map((a) => replaceTerm(a, at, by)) } };
    default:
      return t;
  }
}

/**
 * A relation with the piecewise term at `at` replaced by `by` ({@link replaceTerm}).
 *
 * @example
 * ```ts
 * printRel(replaceRel(guard, "accepts.x[0].$abs[0]", h)); // "[$ge, h, 1]", for [$ge, [$abs, h], 1] and the piece h
 * ```
 */
export function replaceRel(r: Rel, at: Path, by: Term): Rel {
  return { ...r, lhs: replaceTerm(r.lhs, at, by), rhs: replaceTerm(r.rhs, at, by) };
}

/**
 * An opened system with the piecewise term at `at` replaced by `by` wherever it is written ({@link replaceTerm}): in
 * the syms' definitions, the rules, the declared requirements, the dims and the divisions' defining equations. The
 * requirements are kept as resolve gives them.
 *
 * @example
 * ```ts
 * const c = replaceInSystem(opened, "accepts.x[0]", pieces(abs)[1].term); // x: [[$abs, [$sub, w, 4]]]
 * printTerm(c.accepts[0].dims[0]); // "[$neg, [$sub, w, 4]]"
 * ```
 */
export function replaceInSystem(s: OpenedSystem, at: Path, by: Term): OpenedSystem {
  return mapSystem(s, (t) => replaceTerm(t, at, by));
}

/**
 * A term with the operator or `$if` written at `at` replaced by `by`: a sealed term's place in its case's system
 * (spec/levels.md, `latent`). Every other node keeps its path.
 *
 * @example
 * ```ts
 * printTerm(substituteTerm(dim, "accepts.y[0]", { kind: "sym", name: "$sealed:accepts.y[0]", at: "accepts.y[0]" }));
 * // "$sealed:accepts.y[0]", for [$mul, g, k]
 * ```
 */
export function substituteTerm(t: Term, at: Path, by: Term): Term {
  if (t.at === at && (t.kind === "op" || t.kind === "if")) return by;
  switch (t.kind) {
    case "op":
      return { ...t, args: t.args.map((a) => substituteTerm(a, at, by)) };
    case "if": {
      const sub = (u: Term) => substituteTerm(u, at, by);
      const then = sub(t.then);
      return {
        kind: "if",
        cond: { ...t.cond, lhs: sub(t.cond.lhs), rhs: sub(t.cond.rhs) },
        then,
        else: sub(t.else),
        at: t.at,
      };
    }
    case "part":
      return t.written === undefined
        ? t
        : { ...t, written: { ...t.written, args: t.written.args.map((a) => substituteTerm(a, at, by)) } };
    default:
      return t;
  }
}

/** An opened system with `term` applied to every term written in it, the requirements kept as resolve gives them. */
function mapSystem(s: OpenedSystem, term: (t: Term) => Term): OpenedSystem {
  const rel = (r: Rel): Rel => ({ ...r, lhs: term(r.lhs), rhs: term(r.rhs) });
  return {
    ...s,
    syms: s.syms.map((x) => ({ ...x, def: term(x.def) })),
    rules: s.rules.map((r) => ({ ...r, rel: rel(r.rel) })),
    requires: s.requires.map((q) => ({ ...q, term: term(q.term), when: q.when.map(rel) })),
    accepts: s.accepts.map((a) => ({ ...a, dims: a.dims.map(term) })),
    yields: s.yields.map((y) => ({ ...y, dims: y.dims.map(term) })),
    divisions: s.divisions.map((d) => ({
      ...d,
      dividend: term(d.dividend),
      divisor: term(d.divisor),
      rest: term(d.rest),
    })),
  };
}

/** Determine's outcome (spec/format.md, The determination's outcome). */
export type Determination =
  | { readonly outcome: "solvable"; readonly reference: ReferenceDetermination }
  | { readonly outcome: "undetermined"; readonly free: readonly string[] }
  | { readonly outcome: "beyond_profile"; readonly needs: Profile; readonly at: Path | undefined };

function maxLevel(a: Level, b: Level): Level {
  return levelRank(a) >= levelRank(b) ? a : b;
}

/** The level above `level`, or `level` itself at the top. */
function nextLevel(level: Level): Level {
  return LEVELS[Math.min(levelRank(level) + 1, LEVELS.length - 1)] as Level;
}

/** A term above a level that reads an unknown left unbound: the determination is stuck on it. */
interface Stuck {
  /** The level that introduces its operator or relation. */
  readonly level: Level;
  /** Its term path. */
  readonly at: Path;
}

/**
 * The terms under `t`, through syms, whose operator or relation is above `level` and that read a variable of
 * `unbound`, each once, by path.
 */
function stuckTerms(
  system: Pick<System, "syms">,
  t: Term,
  level: Level,
  unbound: ReadonlySet<string>,
  out: Map<Path, Stuck>,
): void {
  const readsUnbound = (r: Set<string>) => [...r].some((v) => unbound.has(v));
  const note = (l: Level, at: Path, reads: Set<string>) => {
    if (levelRank(l) > levelRank(level) && readsUnbound(reads)) out.set(at, { level: l, at });
  };
  switch (t.kind) {
    case "sym": {
      const decl = system.syms.find((s) => s.name === t.name);
      if (decl !== undefined) stuckTerms(system, decl.def, level, unbound, out);
      break;
    }
    case "op":
      note(operatorLevel(t.op), t.at, readsVariables(system, t));
      for (const a of t.args) stuckTerms(system, a, level, unbound, out);
      break;
    case "if":
      note(operatorLevel("$if"), t.at, readsVariables(system, t));
      note(operatorLevel(t.cond.rel), t.cond.at, readsRelVariables(system, t.cond));
      for (const u of [t.cond.lhs, t.cond.rhs, t.then, t.else]) stuckTerms(system, u, level, unbound, out);
      break;
    case "part":
      // A term of an opened division reads its quotient or remainder, and, as written, what its dividend reads.
      if (t.written !== undefined) {
        note(operatorLevel(t.written.op), t.at, readsVariables(system, t));
        for (const a of t.written.args) stuckTerms(system, a, level, unbound, out);
      }
      break;
    case "const":
    case "param":
    case "var":
      break;
  }
}

/**
 * The system's equations, in path order: the accepted dims and the equality rules.
 *
 * @example
 * ```ts
 * equations(system).map((e) => e.at); // ["accepts.a[0]", "accepts.a[1]", "rules.after"]
 * ```
 */
export function equations(system: System): Equation[] {
  const dims: Equation[] = system.accepts.flatMap((s) =>
    s.dims.map((expr, index) => ({ kind: "dim", at: itemPath(s.at, index), shape: s.name, index, expr }) as const),
  );
  const rules: Equation[] = system.rules
    .filter((r) => r.rel.rel === "$eq")
    .map((r) => ({ kind: "rule", at: r.at, name: r.name, lhs: r.rel.lhs, rhs: r.rel.rhs }) as const);
  return [...dims, ...rules].sort((a, b) => compareText(a.at, b.at));
}

/**
 * The opened divisions' defining equations, in path order (spec/levels.md, L3): `e = c·k + m`, each at its first
 * term's first argument.
 *
 * @example
 * ```ts
 * definingEquations(openSystem(system)).map((e) => e.at); // ["accepts.a[0].$div[0]"], for a: [[$div, h, 4], [$mod, h, 4]]
 * ```
 */
export function definingEquations(opened: OpenedSystem): Equation[] {
  return opened.divisions
    .map((d) => ({ kind: "division", at: d.equation, division: d, lhs: d.dividend, rhs: d.rest }) as const)
    .sort((a, b) => compareText(a.at, b.at));
}

/** An equation's sides that may hold an unknown, each with what gives the value it must take. */
function sides(e: Equation): { side: Term; source: Source }[] {
  if (e.kind === "dim") {
    return [{ side: e.expr, source: { kind: "given", shape: e.shape, index: e.index, at: e.at } }];
  }
  return [
    { side: e.lhs, source: { kind: "term", term: e.rhs } },
    { side: e.rhs, source: { kind: "term", term: e.lhs } },
  ];
}

/**
 * The unknowns an equation reads, through syms: variables, and, in an opened system, quotients and remainders.
 *
 * @example
 * ```ts
 * equationReads(system, equations(system)[0]); // Set { "h" }, for `a: [[$add, [$mul, h, tile], 2]]`
 * ```
 */
export function equationReads(system: System, e: Equation): Set<string> {
  return e.kind === "dim"
    ? readsVariables(system, e.expr)
    : readsRelVariables(system, { rel: "$eq", lhs: e.lhs, rhs: e.rhs, at: e.at });
}

/** What determine needs of a system to decide whether an equation defines an unknown. */
class Inverter {
  readonly times: BindingTimes;
  private readonly constants: Evaluator;
  private readonly system: System;
  private readonly invertible: ReadonlySet<ArithOperator>;

  /** An inverter over `system`, through the operators of `invertible`: the level's (invert.ts). */
  constructor(system: System, invertible: ReadonlySet<ArithOperator>) {
    this.system = system;
    this.times = new BindingTimes(system);
    this.constants = new Evaluator(system, CONSTANTS_ONLY);
    this.invertible = invertible;
  }

  /**
   * How equation `e` binds `x`, given the variables `bound`, or `undefined` when it doesn't define it. With
   * `alone`, only as L0 binds: `x` alone on one side, through no syms.
   */
  defines(e: Equation, x: string, bound: ReadonlySet<string>, round: number, alone: boolean): Binding | undefined {
    const reads = equationReads(this.system, e);
    if (!reads.has(x) || ![...reads].every((v) => v === x || bound.has(v))) return undefined;
    const all = sides(e);
    if (all.reduce((n, s) => n + occurrences(this.system, s.side, x), 0) !== 1) return undefined;
    const held = all.find((s) => occurrences(this.system, s.side, x) === 1);
    if (held === undefined) return undefined;
    if (alone && !(held.side.kind === "var" && held.side.name === x)) return undefined;
    const top = held.source.kind === "given" ? "call" : this.times.term(held.source.term);
    const way = findWay(this.system, held.side, x, (t) => this.times.term(t), top, this.invertible);
    if (way === undefined) return undefined;

    // Each requirement at its binding time: a constant outside its membership means the equation never defines x; a
    // parameter's is a determinacy condition; a call's is checked at invoke. The divisor's own requirement is the
    // operator's.
    const conditions: Requirement[] = [];
    for (const [k, step] of way.steps.entries()) {
      for (const r of stepRequirements(step)) {
        if (r.kind === "quotient") {
          // A constant zero quotient over a constant numerator: the equation never defines x. Over a numerator known
          // later, 0 / h = 0 may hold for every h, and the call decides.
          const numerator = step.node.args[0] as Term;
          if (step.time === "constant" && this.times.term(numerator) === "constant" && held.source.kind === "term") {
            const other = this.constants.term(held.source.term);
            const v = other === undefined ? undefined : valuesDown(way, other, (t) => this.constants.term(t))[k];
            if (v?.isZero()) return undefined;
          }
          continue;
        }
        const operand = step.node.args[r.index] as Term;
        const time = this.times.term(operand);
        if (time === "constant") {
          const c = this.constants.term(operand);
          if (c !== undefined && !requirementMembership(r).contains(c)) return undefined;
        }
        if (time === "parameter" && r.kind === "operand") {
          conditions.push({ at: requirementAt(step, r), operand, membership: r.membership, guards: [] });
        }
      }
    }
    conditions.sort((a, b) => compareText(a.at, b.at));
    return { unknown: x, round, at: e.at, equation: e, source: held.source, way, conditions };
  }
}

/** An affine equation that defines nothing, with its coefficients as symbols: a row of a round of blocks. */
interface AffineRow {
  /** The equation. */
  readonly equation: Equation;
  /** Each unknown whose coefficient is not zero, with its coefficient. */
  readonly coefs: ReadonlyMap<string, RatFunc>;
}

/**
 * The first basis of the affine equations among `open`, in path order, in the variables of `scope`: each kept when
 * it raises the rank of those kept before it. Also the equations of `open` that are not affine in them.
 */
function affineBasis(
  symbolic: Symbolic,
  system: System,
  open: readonly Equation[],
  scope: ReadonlySet<string>,
): { basis: AffineRow[]; nonAffine: Equation[] } {
  const rows: AffineRow[] = [];
  const nonAffine: Equation[] = [];
  for (const e of open) {
    const coefs = affineForm(symbolic, system, e, scope);
    if (coefs === undefined) nonAffine.push(e);
    else rows.push({ equation: e, coefs });
  }
  const kept = basis(rows.map((r) => r.coefs));
  return { basis: kept.map((i) => rows[i] as AffineRow), nonAffine };
}

/**
 * The state of the determination on the way to one case: the case's system, what its rounds have bound, and the
 * splits made to reach it (spec/levels.md, L4). A split copies it, one copy for each piece.
 */
interface Node {
  /** The case's opened system: each piecewise term split on the way is its piece. */
  readonly system: OpenedSystem;
  readonly inverter: Inverter;
  readonly symbolic: Symbolic;
  /** The accepted dims and the equality rules of {@link Node.system}, in path order. */
  readonly eqs: readonly Equation[];
  /** The defining equations of {@link Node.system}, in path order. */
  readonly defining: readonly Equation[];
  readonly bound: Map<string, Binding>;
  readonly blocks: Block[];
  readonly boundNames: Set<string>;
  readonly definers: Set<Path>;
  readonly forward: Set<Path>;
  /** Whether the quotients and remainders have joined the unknowns, with the defining equations (L3). */
  joined: boolean;
  /** The number the next round that binds something takes. */
  next: number;
  readonly choices: readonly Choice[];
  /** The guards so far, as each split wrote them, with their piecewise terms. */
  readonly guards: readonly { readonly rel: Rel; readonly term: Path }[];
  /**
   * Each rewrite of a term made on the way, in order: a split's piece in place of its piecewise term, and a sealed
   * term's sym in place of the term. A guard is evaluated with every one applied.
   */
  readonly rewrites: readonly ((t: Term) => Term)[];
  /** The case's system with only its splits' pieces, no node sealed: what a sealed node's definition is read in. */
  readonly unsealed: OpenedSystem;
  /** The nodes sealed so far, in order. */
  readonly seals: readonly Seal[];
}

function nodeOver(
  system: OpenedSystem,
  invertible: ReadonlySet<ArithOperator>,
): Pick<Node, "system" | "inverter" | "symbolic" | "eqs" | "defining"> {
  return {
    system,
    inverter: new Inverter(system, invertible),
    symbolic: new Symbolic(system),
    eqs: equations(system),
    defining: definingEquations(system),
  };
}

/**
 * The piecewise terms under `t`, through syms, that read an unknown of `unbound`, by path. A term of an opened
 * division reads its quotient or remainder, not its dividend, so none under it is read.
 */
function piecewiseReading(
  system: Pick<System, "syms">,
  t: Term,
  unbound: ReadonlySet<string>,
  out: Map<Path, Term>,
): void {
  const note = () => {
    if ([...readsVariables(system, t)].some((k) => unbound.has(k))) out.set(t.at, t);
  };
  switch (t.kind) {
    case "sym": {
      const decl = system.syms.find((s) => s.name === t.name);
      if (decl !== undefined) piecewiseReading(system, decl.def, unbound, out);
      break;
    }
    case "op":
      if (isPiecewise(t)) note();
      for (const a of t.args) piecewiseReading(system, a, unbound, out);
      break;
    case "if":
      note();
      for (const u of [t.cond.lhs, t.cond.rhs, t.then, t.else]) piecewiseReading(system, u, unbound, out);
      break;
    case "const":
    case "param":
    case "var":
    case "part":
      break;
  }
}

/**
 * Determines a contract at a profile within L5 with `latent`: the reference determination, `undetermined` with the variables
 * the accepted shapes never determine, or `beyond_profile` with what the contract needs, for information.
 *
 * From L4, when the rounds bind nothing more and the unknowns left have no under-determined part, the first
 * piecewise term in path order that reads an unknown not yet bound, and that an equation defining nothing reads, is
 * split: a case for each piece, in which the term is that piece and the piece's guards are checks, and in which the
 * rounds go on from the bindings made so far. Internal variables never hold back a split. A piece with a guard false
 * of constants is dropped, a guard true of constants is left out, and a term with one piece left is that piece, with
 * no split. A case left with an under-determined part is beyond profile, needing `propagate`.
 *
 * With `latent`, a case whose rounds and splits bind nothing more seals a node over internal variables, one a round,
 * and its rounds go on; then non-escape, and each sealed node's existence condition (module docs).
 *
 * @example
 * ```ts
 * determine(system, { level: "L1", extensions: [] });
 * // { outcome: "solvable", reference: { cases: [{ bindings: [{ unknown: "b", round: 0, … }, …], … }], … } }
 * ```
 */
export function determine(system: System, profile: Profile): Determination {
  const inverts = levelRank(profile.level) >= levelRank("L1");
  const solvesBlocks = levelRank(profile.level) >= levelRank("L2");
  const opens = levelRank(profile.level) >= levelRank("L3");
  const splits = levelRank(profile.level) >= levelRank("L4");
  const latent = profile.extensions.includes("latent");
  const invertible = levelRank(profile.level) >= levelRank("L5") ? INVERTIBLE_L5 : INVERTIBLE;
  const opened = openSystem(system);
  const variables = system.variables.map((v) => v.name);
  const parts = opened.divisions.flatMap((d) => [d.quotient, d.remainder]);

  // The unknowns the rounds bind, and the equations they bind from: the variables and the accepted dims and the
  // equality rules, until the quotients and remainders join, with the defining equations (spec/levels.md, L3).
  const unknownsOf = (n: Node) => (n.joined ? [...variables, ...parts] : variables);
  const activeOf = (n: Node): Equation[] =>
    n.joined ? [...n.eqs, ...n.defining].sort((a, b) => compareText(a.at, b.at)) : [...n.eqs];
  const whenOf = (n: Node) => n.guards.map((g) => g.rel);

  const bind = (n: Node, b: Binding) => {
    // A determinacy condition of an inversion made after a split holds in its case: its guards are the case's so far.
    const when = whenOf(n);
    const held = when.length === 0 ? b : { ...b, conditions: b.conditions.map((c) => ({ ...c, guards: when })) };
    n.bound.set(held.unknown, held);
    n.boundNames.add(held.unknown);
    n.definers.add(held.at);
  };
  // An opened division whose dividend is bound, and whose quotient and remainder are not, is bound with it.
  const withDividends = (n: Node) => {
    for (let grew = true; grew; ) {
      grew = false;
      for (const d of n.system.divisions) {
        if (n.forward.has(d.at) || n.boundNames.has(d.quotient) || n.boundNames.has(d.remainder)) continue;
        if (![...readsVariables(n.system, d.dividend)].every((k) => n.boundNames.has(k))) continue;
        n.forward.add(d.at);
        n.boundNames.add(d.quotient);
        n.boundNames.add(d.remainder);
        grew = true;
      }
    }
  };

  // A round binds each unknown still unbound from the first equation in path order that defines it from the
  // unknowns bound before the round; L0's rounds take only equality rules and defining equations with the unknown, a
  // variable, alone on one side.
  const round = (n: Node, k: number, alone: boolean): boolean => {
    const before = new Set(n.boundNames);
    const active = activeOf(n);
    let any = false;
    for (const x of unknownsOf(n)) {
      if (n.boundNames.has(x)) continue;
      for (const e of active) {
        if (n.definers.has(e.at) || (alone && e.kind === "dim")) continue;
        const b = n.inverter.defines(e, x, before, k, alone);
        if (b === undefined) continue;
        bind(n, b);
        any = true;
        break;
      }
    }
    withDividends(n);
    return any;
  };

  // A round of blocks: the first basis of the affine equations that define nothing and read, among the unknowns
  // not bound, only those of the round, its decomposition, and each block of the well-determined part that reads,
  // among them, only its own.
  const blockRound = (n: Node, k: number): boolean => {
    const scope = unknownsOf(n)
      .filter((v) => !n.boundNames.has(v))
      .sort(compareUnknowns);
    const inScope = new Set(scope);
    const open = activeOf(n).filter(
      (e) =>
        !n.definers.has(e.at) && [...equationReads(n.system, e)].every((x) => n.boundNames.has(x) || inScope.has(x)),
    );
    const { basis: rows } = affineBasis(n.symbolic, n.system, open, inScope);
    const edges = rows.map((r) => [...r.coefs.keys()]);
    const reads = rows.map((r) => [...equationReads(n.system, r.equation)].filter((v) => inScope.has(v)));
    const found: Block[] = [];
    for (const blk of decompose(edges, scope).blocks) {
      const own = new Set(blk.columns);
      if (!blk.rows.every((r) => (reads[r] ?? []).every((v) => own.has(v)))) continue;
      const members = blk.rows
        .map((r) => rows[r] as AffineRow)
        .sort((a, b) => compareText(a.equation.at, b.equation.at));
      const columns = [...blk.columns].sort(compareUnknowns);
      const det = determinant(members.map((m) => columns.map((v) => m.coefs.get(v) ?? RatFunc.ZERO)));
      const time = n.symbolic.stage(det);
      const numerator = det.reduced().num;
      found.push({
        equations: members.map((m) => m.equation),
        unknowns: columns,
        round: k,
        scope,
        time,
        condition: time === "parameter",
        numerator,
        symbols: new Map(numerator.symbols().map((x) => [x, n.symbolic.symbolTerm(x) as Term])),
        when: whenOf(n),
      });
    }
    for (const b of found) {
      n.blocks.push(b);
      for (const v of b.unknowns) n.boundNames.add(v);
      for (const e of b.equations) n.definers.add(e.at);
    }
    withDividends(n);
    return found.length > 0;
  };

  // Lowest level first: L0's rounds until one binds nothing, then a round of inversion, or else of blocks, and L0's
  // again, until neither binds anything.
  const rounds = (n: Node) => {
    for (;;) {
      while (round(n, n.next, true)) n.next++;
      if (!inverts) break;
      if (round(n, n.next, false) || (solvesBlocks && blockRound(n, n.next))) {
        n.next++;
        continue;
      }
      break;
    }
  };

  // The under-determined part of the unknowns `names` left unbound: below L2, over the equations that define none,
  // with an edge wherever one reads an unknown; from L2, over the first basis of the affine ones, with an edge
  // wherever a coefficient is not zero, and the rest, with an edge wherever one reads an unknown.
  const underPart = (n: Node, open: readonly Equation[], names: ReadonlySet<string>): string[] => {
    if (solvesBlocks) {
      const { basis: rows, nonAffine } = affineBasis(n.symbolic, n.system, open, names);
      const edges = [
        ...rows.map((r) => [...r.coefs.keys()]),
        ...nonAffine.map((e) => [...equationReads(n.system, e)].filter((v) => names.has(v))),
      ];
      return underDetermined(edges, [...names]);
    }
    const rows = open.map((e) => [...equationReads(n.system, e)].filter((v) => names.has(v)));
    return underDetermined(rows, [...names]);
  };

  // A node whose rounds are done, with unknowns left unbound and nothing to split: why it is not solved.
  const unsolved = (n: Node, unboundVars: readonly VarDecl[], unboundParts: readonly string[]): Determination => {
    const open = activeOf(n).filter((e) => !n.definers.has(e.at));
    // Below L3, a quotient or a remainder is never an unknown: one not bound is read only through a term above the
    // level, which leaves the rounds stuck on it.
    const stuck = stuckOn(n.system, profile, new Set([...unboundVars.map((v) => v.name), ...unboundParts]), open);
    if (stuck !== undefined) return stuck;
    // An internal variable the rounds leave unbound needs `latent`, which this determination doesn't implement: that
    // is decided before the under-determined part, since sealing may bind more.
    const internal = unboundVars.find((v) => v.witness === "internal");
    if (internal !== undefined) {
      const level = levelRank(profile.level) >= levelRank("L2") ? profile.level : "L2";
      return { outcome: "beyond_profile", needs: { level, extensions: ["latent"] }, at: internal.at };
    }
    const names = new Set([...unboundVars.map((v) => v.name), ...(opens ? unboundParts : [])]);
    const part = unboundParts[0] === undefined ? undefined : unknownOf(unboundParts[0]);
    const first = unboundVars[0]?.at ?? (part?.kind === "part" ? part.division : undefined);
    const propagate: Determination = {
      outcome: "beyond_profile",
      needs: { level: profile.level, extensions: ["propagate"] },
      at: first,
    };
    if (solvesBlocks) {
      const free = underPart(n, open, names);
      // An under-determined part that holds a quotient or a remainder leaves a stride family, which L3 doesn't
      // decide; one left in a case leaves a family that its guards and the memberships may pin, which L4 doesn't.
      if (free.some((k) => !isVariableKey(k)) || (free.length > 0 && n.choices.length > 0)) return propagate;
      if (free.length > 0) return { outcome: "undetermined", free: [...free].sort(compareText) };
      return { outcome: "beyond_profile", needs: { level: profile.level, extensions: ["monomial"] }, at: first };
    }
    if (inverts) {
      const free = underPart(n, open, names);
      if (free.length > 0) return { outcome: "undetermined", free };
    }
    return { outcome: "beyond_profile", needs: { level: nextLevel(profile.level), extensions: [] }, at: first };
  };

  // The pieces of the piecewise term `t` left in a node, each with its guards: a piece with a guard false of
  // constants is dropped, and a guard true of constants is left out (spec/levels.md, L4).
  const piecesLeft = (n: Node, t: Term): { index: number; piece: Piece; kept: Rel[] }[] => {
    const constants = new Evaluator(n.system, CONSTANTS_ONLY);
    return pieces(t).flatMap((piece, index) => {
      const values = piece.guards.map((g) => constants.rel(g));
      if (values.includes(false)) return [];
      return [{ index, piece, kept: piece.guards.filter((_, j) => values[j] === undefined) }];
    });
  };

  // A node in which the piecewise term `t` is `piece`: a case of its split, with the choice and the guards kept, or,
  // when no choice is made, the same case.
  const withPiece = (
    n: Node,
    t: Term,
    piece: Piece,
    choice: { index: number; kept: readonly Rel[] } | undefined,
  ): Node => ({
    ...nodeOver(replaceInSystem(n.system, t.at, piece.term), invertible),
    bound: new Map(n.bound),
    blocks: [...n.blocks],
    boundNames: new Set(n.boundNames),
    definers: new Set(n.definers),
    forward: new Set(n.forward),
    joined: n.joined,
    next: n.next,
    choices: choice === undefined ? n.choices : [...n.choices, { term: t.at, piece: choice.index }],
    guards: choice === undefined ? n.guards : [...n.guards, ...choice.kept.map((rel) => ({ rel, term: t.at }))],
    rewrites: [...n.rewrites, (u: Term) => replaceTerm(u, t.at, piece.term)],
    unsealed: replaceInSystem(n.unsealed, t.at, piece.term),
    seals: n.seals,
  });

  // With `latent`, seals the first node, in the path order of the equations that define nothing, that one of them
  // has alone on a side: a sym or a term that reads, among the unknowns not bound, only internal variables, and one at
  // least, with no unknown not bound on the other side (spec/levels.md, `latent`). Gives the node in which it is
  // sealed, in a round of its own, or `undefined` when there is none.
  const seal = (n: Node): Node | undefined => {
    const internal = new Set(
      system.variables.filter((v) => v.witness === "internal" && !n.boundNames.has(v.name)).map((v) => v.name),
    );
    if (internal.size === 0) return undefined;
    const known = (k: string) => n.boundNames.has(k);
    for (const e of activeOf(n)) {
      if (n.definers.has(e.at)) continue;
      for (const { side, source } of sides(e)) {
        if (side.kind !== "sym" && side.kind !== "op" && side.kind !== "if") continue;
        const reads = [...readsVariables(n.system, side)];
        if (!reads.some((k) => internal.has(k)) || !reads.every((k) => known(k) || internal.has(k))) continue;
        if (source.kind === "term" && ![...readsVariables(n.system, source.term)].every(known)) continue;
        return sealed(n, e, side, source);
      }
    }
    return undefined;
  };

  // The node in which `node`, a side of `e`, is sealed by `e`'s other side, `source`.
  const sealed = (n: Node, e: Equation, node: Term, source: Source): Node => {
    const decl = node.kind === "sym" ? n.system.syms.find((x) => x.name === node.name) : undefined;
    const path = decl?.at ?? node.at;
    const sym = `$sealed:${path}`;
    const ref: Term = { kind: "sym", name: sym, at: decl?.def.at ?? node.at };
    // The value it takes: the other side's, or, for an accepted dim, a variable's bound from the given value.
    const key = `${sym}#given`;
    const given: Binding | undefined =
      source.kind === "given"
        ? { unknown: key, round: n.next, at: e.at, equation: e, source, way: { steps: [] }, conditions: [] }
        : undefined;
    const value: Term = source.kind === "given" ? { kind: "var", name: key, at: `${path}#given` } : source.term;
    const own: SymDecl = { name: sym, at: path, def: value, membership: undefined };
    const rewrite = (t: Term) => (node.kind === "sym" ? t : substituteTerm(t, node.at, ref));
    const next =
      node.kind === "sym"
        ? { ...n.system, syms: [...n.system.syms.map((x) => (x.name === node.name ? { ...x, def: ref } : x)), own] }
        : (() => {
            const s = mapSystem(n.system, rewrite);
            return { ...s, syms: [...s.syms, own] };
          })();
    const boundNames = new Set(n.boundNames);
    if (given !== undefined) boundNames.add(key);
    const operand: Term = decl === undefined ? node : { kind: "sym", name: decl.name, at: path };
    const s: Seal = {
      node: decl === undefined ? { kind: "term", at: node.at } : { kind: "sym", name: decl.name },
      path,
      operand,
      at: e.at,
      round: n.next,
      sym,
      given,
      time: source.kind === "given" ? "call" : n.inverter.times.term(source.term),
    };
    return {
      ...nodeOver(next, invertible),
      bound: new Map(n.bound),
      blocks: [...n.blocks],
      boundNames,
      definers: new Set([...n.definers, e.at]),
      forward: new Set(n.forward),
      joined: n.joined,
      next: n.next + 1,
      choices: n.choices,
      guards: n.guards,
      rewrites: [...n.rewrites, rewrite],
      unsealed: n.unsealed,
      seals: [...n.seals, s],
    };
  };

  // Non-escape: the internal variables of `left` that an equation, a check or a yielded dim reads other than through
  // a sealed node, sorted. A variable's own membership doesn't count.
  const escaping = (n: Node, left: ReadonlySet<string>): string[] => {
    const s = n.system;
    const reads = new Set<string>();
    for (const a of s.accepts) for (const d of a.dims) readsVariables(s, d, reads);
    for (const r of s.rules) readsRelVariables(s, r.rel, reads);
    for (const q of s.requires) {
      readsVariables(s, q.term, reads);
      for (const w of q.when) readsRelVariables(s, w, reads);
    }
    for (const y of s.yields) for (const d of y.dims) readsVariables(s, d, reads);
    for (const d of s.divisions) {
      readsVariables(s, d.dividend, reads);
      readsVariables(s, d.rest, reads);
    }
    for (const x of s.syms) if (x.membership !== undefined) readsVariables(s, x.def, reads);
    for (const g of n.guards) readsRelVariables(s, rewritten(n, g.rel), reads);
    return [...reads].filter((k) => left.has(k)).sort(compareText);
  };

  // Each sealed node's existence condition, by its sym, or the first node in path order whose condition isn't
  // decided (latent.ts): a sealed product, whose variables other sealed products may share where each has a private
  // one, or a sealed affine node, whose variables no other sealed node reads.
  const existenceOf = (n: Node, left: ReadonlySet<string>): Map<string, Membership> | Seal => {
    const u = n.unsealed;
    const membership = (name: string) => system.variables.find((v) => v.name === name)?.membership as Membership;
    const reads = n.seals.map((s) => [...readsVariables(u, s.operand)].filter((k) => left.has(k)));
    const readers = (v: string) => reads.flatMap((r, j) => (r.includes(v) ? [j] : []));
    const products = n.seals.map((s) => productOf(u, s.operand, left));
    const isPrivate = (v: string) => readers(v).length === 1;
    const out = new Map<string, Membership>();
    const order = n.seals.map((s, i) => ({ s, i })).sort((a, b) => compareText(a.s.path, b.s.path));
    for (const { s, i } of order) {
      const vars = products[i];
      let m: Membership | undefined;
      if (vars !== undefined) {
        const shared = vars.filter((v) => !isPrivate(v));
        // A shared variable is an integer from 1, and every sealed node that reads it is a product with a private one.
        const ok = shared.every(
          (v) => shareable(membership(v)) && readers(v).every((j) => products[j]?.some(isPrivate) === true),
        );
        m = ok ? productExistence(vars.map(membership)) : undefined;
      } else {
        const own = reads[i] ?? [];
        m = own.every(isPrivate) ? affineOf(u, s.operand, own, membership) : undefined;
      }
      if (m === undefined) return s;
      out.set(s.sym, m);
    }
    return out;
  };

  const caseOf = (n: Node, existence: ReadonlyMap<string, Membership> = new Map()): DeterminedCase => {
    // Each sealed node's sym holds its existence condition: what reads the node reads a value checked against it.
    const opened: OpenedSystem =
      existence.size === 0
        ? n.system
        : {
            ...n.system,
            syms: n.system.syms.map((x) => ({ ...x, membership: existence.get(x.name) ?? x.membership })),
          };
    const times = new BindingTimes(opened);
    const guards = n.guards.map((g) => {
      const check = rewritten(n, g.rel);
      return { rel: g.rel, check, term: g.term, time: times.rel(check) };
    });
    const checks = [...n.eqs, ...n.defining].map((e) => e.at).filter((at) => !n.definers.has(at));
    return {
      opened,
      choices: n.choices,
      guards,
      bindings: [...n.bound.values()].sort((a, b) => a.round - b.round || compareText(a.at, b.at)),
      blocks: [...n.blocks].sort((a, b) => a.round - b.round || compareText(firstPath(a), firstPath(b))),
      forward: [...n.forward].sort(compareText),
      sealed: [...n.seals].sort((a, b) => a.round - b.round || compareText(a.at, b.at)),
      checks: checks.sort(compareText),
    };
  };

  // With `latent`, what follows the rounds once nothing more is split or sealed: the under-determined part and beyond
  // profile over the public variables and the quotients and remainders, then non-escape, then the existence
  // conditions; the case, or why the contract is not solved.
  const finish = (n: Node, unboundVars: readonly VarDecl[], unboundParts: readonly string[]) => {
    if (!latent) return unsolved(n, unboundVars, unboundParts);
    const left = new Set(unboundVars.filter((v) => v.witness === "internal").map((v) => v.name));
    const publics = unboundVars.filter((v) => v.witness !== "internal");
    const escapes = escaping(n, left);
    if (publics.length > 0 || unboundParts.length > 0) {
      const d = unsolved(n, publics, unboundParts);
      if (d.outcome !== "undetermined") return d;
      return { outcome: "undetermined", free: [...new Set([...d.free, ...escapes])].sort(compareText) } as const;
    }
    if (escapes.length > 0) return { outcome: "undetermined", free: escapes } as const;
    const existence = existenceOf(n, left);
    if (!(existence instanceof Map)) {
      return {
        outcome: "beyond_profile",
        needs: { level: profile.level, extensions: ["latent"] },
        at: existence.path,
      } as const;
    }
    cases.push(caseOf(n, existence));
    return undefined;
  };

  // Runs a node's rounds to the end, and gives its cases, splitting where the level does, and then sealing, with
  // `latent`, or why it is not solved.
  const cases: DeterminedCase[] = [];
  const solve = (n: Node): Determination | undefined => {
    rounds(n);
    // When a round of blocks binds nothing, the quotients and remainders join the unknowns, with the defining
    // equations.
    if (opens && !n.joined && parts.some((k) => !n.boundNames.has(k))) {
      n.joined = true;
      rounds(n);
    }
    const unboundVars = system.variables
      .filter((v) => !n.boundNames.has(v.name))
      .sort((a, b) => compareText(a.at, b.at));
    const unboundParts = parts.filter((k) => !n.boundNames.has(k));
    if (unboundVars.length === 0 && unboundParts.length === 0) {
      cases.push(caseOf(n));
      return undefined;
    }
    if (splits) {
      const names = new Set([...unboundVars.map((v) => v.name), ...unboundParts]);
      // Internal variables never hold back a split: the under-determined part that decides holds the public
      // variables, and the quotients and remainders.
      const deciding = new Set([
        ...unboundVars.filter((v) => v.witness !== "internal").map((v) => v.name),
        ...unboundParts,
      ]);
      const open = activeOf(n).filter((e) => !n.definers.has(e.at));
      if (underPart(n, open, deciding).length === 0) {
        const found = new Map<Path, Term>();
        for (const e of open) for (const s of sides(e)) piecewiseReading(n.system, s.side, names, found);
        const first = [...found.keys()].sort(compareText)[0];
        const t = first === undefined ? undefined : found.get(first);
        if (t !== undefined) {
          const left = piecesLeft(n, t);
          // One piece left is no split: the term is that piece, and no case has a choice from it.
          const only = left.length === 1 ? left[0] : undefined;
          if (only !== undefined) return solve(withPiece(n, t, only.piece, undefined));
          for (const { index, piece, kept } of left) {
            const failed = solve(withPiece(n, t, piece, { index, kept }));
            if (failed !== undefined) return failed;
          }
          return undefined;
        }
      }
    }
    // Sealing comes after every split the level performs, and the rounds go on after it.
    const next = latent ? seal(n) : undefined;
    if (next !== undefined) return solve(next);
    return finish(n, unboundVars, unboundParts);
  };

  const root: Node = {
    ...nodeOver(opened, invertible),
    bound: new Map(),
    blocks: [],
    boundNames: new Set(),
    definers: new Set(),
    forward: new Set(),
    joined: false,
    next: 1,
    choices: [],
    guards: [],
    rewrites: [],
    unsealed: opened,
    seals: [],
  };
  // Round 0: direct reads, from the first accepted dim in path order.
  for (const e of root.eqs) {
    if (e.kind !== "dim" || e.expr.kind !== "var" || root.boundNames.has(e.expr.name)) continue;
    const b = root.inverter.defines(e, e.expr.name, new Set(), 0, true);
    if (b !== undefined) bind(root, b);
  }
  withDividends(root);
  const failed = solve(root);
  if (failed !== undefined) return failed;

  // Each condition once for each `when`, in case order, then ordered by `at`, a stable sort.
  const conditions = new Map<string, Requirement>();
  const blockConditions = new Map<string, Block>();
  const existence = new Map<string, ExistenceCondition>();
  for (const c of cases) {
    for (const b of c.bindings) {
      for (const r of b.conditions) {
        const key = `${r.at} ${printTerm(r.operand)} ${r.guards.map(printRel).join(" ")}`;
        if (!conditions.has(key)) conditions.set(key, r);
      }
    }
    for (const k of c.blocks) {
      if (!k.condition) continue;
      const key = `${k.equations.map((e) => e.at).join(" ")} ${k.when.map(printRel).join(" ")}`;
      if (!blockConditions.has(key)) blockConditions.set(key, k);
    }
    // Each existence condition once for each node and membership: it has no guards.
    for (const s of c.sealed) {
      const m = c.opened.syms.find((x) => x.name === s.sym)?.membership as Membership;
      const key = `${s.path} ${printTerm(s.operand)} ${membershipText(m)}`;
      if (existence.has(key)) continue;
      existence.set(key, {
        requirement: { at: s.path, operand: s.operand, membership: m, guards: [] },
        time: s.time,
        system: c.opened,
        value: { kind: "sym", name: s.sym, at: s.path },
      });
    }
  }
  return {
    outcome: "solvable",
    reference: {
      cases: cases as [DeterminedCase, ...DeterminedCase[]],
      conditions: [...conditions.values()].sort((a, b) => compareText(a.at, b.at)),
      blockConditions: [...blockConditions.values()],
      existence: [...existence.values()].sort((a, b) => compareText(a.requirement.at, b.requirement.at)),
    },
  };
}

/** A relation as a case evaluates it: with every rewrite made on the way to the case applied to its sides. */
function rewritten(n: Pick<Node, "rewrites">, r: Rel): Rel {
  let lhs = r.lhs;
  let rhs = r.rhs;
  for (const f of n.rewrites) {
    lhs = f(lhs);
    rhs = f(rhs);
  }
  return { ...r, lhs, rhs };
}

/** A membership's text, by its data: two memberships with the same text hold the same keys. */
function membershipText(m: Membership): string {
  return Object.entries(m.data())
    .map(([k, v]) => `${k}: ${Array.isArray(v) ? v.join(" ") : String(v)}`)
    .join(", ");
}

/**
 * The variables of a sealed product (spec/levels.md, `latent`): its definition, through syms, is a product of
 * internal variables of `left`, each once, nested products flattened; `undefined` for any other node.
 */
function productOf(system: Pick<System, "syms">, t: Term, left: ReadonlySet<string>): string[] | undefined {
  const factors: string[] = [];
  const visit = (u: Term): boolean => {
    switch (u.kind) {
      case "var":
        if (!left.has(u.name) || factors.includes(u.name)) return false;
        factors.push(u.name);
        return true;
      case "sym": {
        const def = system.syms.find((s) => s.name === u.name)?.def;
        return def !== undefined && visit(def);
      }
      case "op":
        return u.op === "$mul" && u.args.every(visit);
      default:
        return false;
    }
  };
  if (t.kind === "var" || !visit(t) || factors.length < 2) return undefined;
  return factors;
}

/**
 * The existence condition of a sealed affine node over the internal variables `vars` (spec/levels.md, `latent`):
 * its definition, through syms, is `a₁·h₁ + … + aₙ·hₙ + b`, each variable occurring once, with constant integers
 * `aᵢ ≠ 0` and `b`; `undefined` for any other node, or one whose condition isn't decided (latent.ts).
 */
function affineOf(
  system: Pick<System, "syms">,
  t: Term,
  vars: readonly string[],
  membership: (name: string) => Membership,
): Membership | undefined {
  if (vars.length === 0 || !vars.every((v) => occurrences(system, t, v) === 1)) return undefined;
  const constants = new Evaluator(system, CONSTANTS_ONLY);
  const form = linearize(
    system,
    t,
    new Set(vars),
    numeric((u) => constants.term(u)),
  );
  if (form === undefined || !form.rest.isInteger()) return undefined;
  const terms: AffineTerm[] = [];
  for (const v of vars) {
    const c = form.coefs.get(v);
    if (c === undefined || !c.isInteger() || c.isZero()) return undefined;
    terms.push({ coefficient: c.num, membership: membership(v) });
  }
  return affineExistence(terms, form.rest.num);
}

/** A block's first equation's path, in path order. */
export function firstPath(b: Pick<Block, "equations">): Path {
  return (b.equations[0] as Equation).at;
}

/**
 * Whether the rounds are stuck above the level: an equation that defines nothing reads an unknown of `unbound`,
 * through syms, through a term whose operator or relation is above the profile's level. Then the contract is beyond profile,
 * needing the highest such level, at the first such equation in path order.
 */
function stuckOn(
  system: System,
  profile: Profile,
  unbound: ReadonlySet<string>,
  open: readonly Equation[],
): Determination | undefined {
  let level: Level | undefined;
  let at: Path | undefined;
  for (const e of [...open].sort((a, b) => compareText(a.at, b.at))) {
    const stuck = new Map<Path, Stuck>();
    for (const s of sides(e)) stuckTerms(system, s.side, profile.level, unbound, stuck);
    if (stuck.size === 0) continue;
    at ??= e.at;
    level = [...stuck.values()].reduce<Level>((l, t) => maxLevel(l, t.level), level ?? profile.level);
  }
  return level === undefined ? undefined : { outcome: "beyond_profile", needs: { level, extensions: [] }, at };
}

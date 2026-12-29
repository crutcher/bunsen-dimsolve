/**
 * Stage 3, determine (spec/stages.md): the reference determination at L0 to L3, or why there is none.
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
 * parameter, it is a **determinacy condition**, which the template publishes and instantiate checks, or, for the
 * value a quotient must take, a vacuity check at instantiate; at a call, invoke checks it.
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
 * An internal variable is an unknown as a public one is, and the rounds bind it where they can. One they leave
 * unbound needs the `latent` extension, which this determination doesn't implement: the contract is beyond profile,
 * needing `latent`, decided after the check for a term above the level and before the under-determined part
 * (spec/levels.md, `latent`). So the under-determined part, and `free`, hold only public variables.
 *
 * @module
 */

import { affineForm, Symbolic } from "./affine.js";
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
import { findWay, occurrences, requirementAt, stepRequirements, valuesDown, type Way } from "./invert.js";
import { decompose, underDetermined } from "./matching.js";
import { Membership } from "./membership.js";
import { compareText, type Path } from "./path.js";
import { type Poly, RatFunc } from "./poly.js";
import { LEVELS, type Level, levelRank, type Profile } from "./profile.js";
import { operatorLevel } from "./syntax.js";
import {
  type BindingTime,
  printTerm,
  type Requirement,
  readsRelVariables,
  readsVariables,
  type System,
  type Term,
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
}

/**
 * The reference determination of a solvable contract (spec/format.md, The determination's outcome): at L0 to L3,
 * one case, with each unknown's binding and each block in round order, the divisions bound with their dividends, and
 * the equations that define nothing. Its equations and ways are over its opened system (divisions.ts).
 */
export interface ReferenceDetermination {
  /** The opened system its equations, bindings and blocks are over. */
  readonly opened: OpenedSystem;
  /** Each unknown's binding, by round, then by path. */
  readonly bindings: readonly Binding[];
  /** Each block, by round, then by its first equation's path. */
  readonly blocks: readonly Block[];
  /**
   * The paths of the opened divisions bound with their dividends, sorted: their quotients and remainders are computed
   * forward, and their defining equations hold.
   */
  readonly forward: readonly Path[];
  /**
   * The paths of the equations that define nothing, sorted: accepted dims, equality rules, and the defining equations
   * of opened divisions.
   */
  readonly checks: readonly Path[];
  /** The determinacy conditions of every binding, ordered by `at`, each once: requirements, not block conditions. */
  readonly conditions: readonly Requirement[];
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
    s.dims.map((expr, index) => ({ kind: "dim", at: expr.at, shape: s.name, index, expr }) as const),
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

  constructor(system: System) {
    this.system = system;
    this.times = new BindingTimes(system);
    this.constants = new Evaluator(system, CONSTANTS_ONLY);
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
    const way = findWay(this.system, held.side, x, (t) => this.times.term(t), top);
    if (way === undefined) return undefined;

    // Each "nonzero" at its binding time: a constant zero means the equation never defines x; a parameter's is a
    // determinacy condition; a call's is checked at invoke. The divisor's own requirement is the operator's.
    const conditions: Requirement[] = [];
    for (const [k, step] of way.steps.entries()) {
      for (const r of stepRequirements(step)) {
        if (r.kind === "quotient") {
          if (step.time === "constant" && held.source.kind === "term") {
            const other = this.constants.term(held.source.term);
            const v = other === undefined ? undefined : valuesDown(way, other, (t) => this.constants.term(t))[k];
            if (v?.isZero()) return undefined;
          }
          continue;
        }
        const operand = step.node.args[r.index] as Term;
        const time = this.times.term(operand);
        if (time === "constant" && this.constants.term(operand)?.isZero()) return undefined;
        if (time === "parameter" && r.kind === "operand") {
          conditions.push({ at: requirementAt(step, r), operand, membership: Membership.RAT_NE_0, guards: [] });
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
 * Determines a contract at a profile within L3: the reference determination, `undetermined` with the variables
 * the accepted shapes never determine, or `beyond_profile` with what the contract needs, for information.
 *
 * @example
 * ```ts
 * determine(system, { level: "L1", extensions: [] });
 * // { outcome: "solvable", reference: { bindings: [{ unknown: "b", round: 0, … }, …], blocks: [], checks: […], … } }
 * ```
 */
export function determine(system: System, profile: Profile): Determination {
  const inverts = levelRank(profile.level) >= levelRank("L1");
  const solvesBlocks = levelRank(profile.level) >= levelRank("L2");
  const opens = levelRank(profile.level) >= levelRank("L3");
  const opened = openSystem(system);
  const inverter = new Inverter(opened);
  const symbolic = new Symbolic(opened);
  const eqs = equations(opened);
  const defining = definingEquations(opened);
  const bound = new Map<string, Binding>();
  const blocks: Block[] = [];
  const boundNames = new Set<string>();
  const definers = new Set<Path>();
  const forward = new Set<Path>();
  const variables = system.variables.map((v) => v.name);
  const parts = opened.divisions.flatMap((d) => [d.quotient, d.remainder]);
  // The unknowns the rounds bind, and the equations they bind from: the variables and the accepted dims and the
  // equality rules, until the quotients and remainders join, with the defining equations (spec/levels.md, L3).
  let unknowns = variables;
  let active = eqs;
  const bind = (b: Binding) => {
    bound.set(b.unknown, b);
    boundNames.add(b.unknown);
    definers.add(b.at);
  };
  // An opened division whose dividend is bound, and whose quotient and remainder are not, is bound with it.
  const withDividends = () => {
    for (let grew = true; grew; ) {
      grew = false;
      for (const d of opened.divisions) {
        if (forward.has(d.at) || boundNames.has(d.quotient) || boundNames.has(d.remainder)) continue;
        if (![...readsVariables(opened, d.dividend)].every((k) => boundNames.has(k))) continue;
        forward.add(d.at);
        boundNames.add(d.quotient);
        boundNames.add(d.remainder);
        grew = true;
      }
    }
  };

  // Round 0: direct reads, from the first accepted dim in path order.
  for (const e of eqs) {
    if (e.kind !== "dim" || e.expr.kind !== "var" || boundNames.has(e.expr.name)) continue;
    const b = inverter.defines(e, e.expr.name, new Set(), 0, true);
    if (b !== undefined) bind(b);
  }
  withDividends();

  // A round binds each unknown still unbound from the first equation in path order that defines it from the
  // unknowns bound before the round; L0's rounds take only equality rules and defining equations with the unknown, a
  // variable, alone on one side.
  const round = (n: number, alone: boolean): boolean => {
    const before = new Set(boundNames);
    let any = false;
    for (const x of unknowns) {
      if (boundNames.has(x)) continue;
      for (const e of active) {
        if (definers.has(e.at) || (alone && e.kind === "dim")) continue;
        const b = inverter.defines(e, x, before, n, alone);
        if (b === undefined) continue;
        bind(b);
        any = true;
        break;
      }
    }
    withDividends();
    return any;
  };

  // A round of blocks: the first basis of the affine equations that define nothing and read, among the unknowns
  // not bound, only those of the round, its decomposition, and each block of the well-determined part that reads,
  // among them, only its own.
  const blockRound = (n: number): boolean => {
    const scope = unknowns.filter((v) => !boundNames.has(v)).sort(compareUnknowns);
    const inScope = new Set(scope);
    const open = active.filter(
      (e) => !definers.has(e.at) && [...equationReads(opened, e)].every((k) => boundNames.has(k) || inScope.has(k)),
    );
    const { basis: rows } = affineBasis(symbolic, opened, open, inScope);
    const edges = rows.map((r) => [...r.coefs.keys()]);
    const reads = rows.map((r) => [...equationReads(opened, r.equation)].filter((v) => inScope.has(v)));
    const found: Block[] = [];
    for (const blk of decompose(edges, scope).blocks) {
      const own = new Set(blk.columns);
      if (!blk.rows.every((r) => (reads[r] ?? []).every((v) => own.has(v)))) continue;
      const members = blk.rows
        .map((r) => rows[r] as AffineRow)
        .sort((a, b) => compareText(a.equation.at, b.equation.at));
      const columns = [...blk.columns].sort(compareUnknowns);
      const det = determinant(members.map((m) => columns.map((v) => m.coefs.get(v) ?? RatFunc.ZERO)));
      const time = symbolic.stage(det);
      const numerator = det.reduced().num;
      found.push({
        equations: members.map((m) => m.equation),
        unknowns: columns,
        round: n,
        scope,
        time,
        condition: time === "parameter",
        numerator,
        symbols: new Map(numerator.symbols().map((x) => [x, symbolic.symbolTerm(x) as Term])),
      });
    }
    for (const b of found) {
      blocks.push(b);
      for (const v of b.unknowns) boundNames.add(v);
      for (const e of b.equations) definers.add(e.at);
    }
    withDividends();
    return found.length > 0;
  };

  let next = 1;
  const rounds = () => {
    for (;;) {
      while (round(next, true)) next++;
      if (!inverts) break;
      if (round(next, false) || (solvesBlocks && blockRound(next))) {
        next++;
        continue;
      }
      break;
    }
  };
  rounds();
  // When a round of blocks binds nothing, the quotients and remainders join the unknowns, with the defining equations.
  if (opens && parts.some((k) => !boundNames.has(k))) {
    unknowns = [...variables, ...parts];
    active = [...eqs, ...defining].sort((a, b) => compareText(a.at, b.at));
    rounds();
  }

  const unboundVars = system.variables.filter((v) => !boundNames.has(v.name)).sort((a, b) => compareText(a.at, b.at));
  const unboundParts = parts.filter((k) => !boundNames.has(k));
  if (unboundVars.length > 0 || unboundParts.length > 0) {
    const open = active.filter((e) => !definers.has(e.at));
    // Below L3, a quotient or a remainder is never an unknown: one not bound is read only through a term above the
    // level, which leaves the rounds stuck on it.
    const stuck = stuckOn(opened, profile, new Set([...unboundVars.map((v) => v.name), ...unboundParts]), open);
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
    if (solvesBlocks) {
      const { basis: rows, nonAffine } = affineBasis(symbolic, opened, open, names);
      const edges = [
        ...rows.map((r) => [...r.coefs.keys()]),
        ...nonAffine.map((e) => [...equationReads(opened, e)].filter((v) => names.has(v))),
      ];
      const free = underDetermined(edges, [...names]);
      // An under-determined part that holds a quotient or a remainder leaves a stride family, which L3 doesn't decide.
      if (free.some((k) => !isVariableKey(k))) {
        return { outcome: "beyond_profile", needs: { level: profile.level, extensions: ["propagate"] }, at: first };
      }
      if (free.length > 0) return { outcome: "undetermined", free: [...free].sort(compareText) };
      return { outcome: "beyond_profile", needs: { level: "L2", extensions: ["monomial"] }, at: first };
    }
    if (inverts) {
      const rows = open.map((e) => [...equationReads(opened, e)].filter((v) => names.has(v)));
      const free = underDetermined(rows, [...names]);
      if (free.length > 0) return { outcome: "undetermined", free };
    }
    return { outcome: "beyond_profile", needs: { level: nextLevel(profile.level), extensions: [] }, at: first };
  }

  const bindings = [...bound.values()].sort((a, b) => a.round - b.round || compareText(a.at, b.at));
  const checks = [...eqs, ...defining].map((e) => e.at).filter((at) => !definers.has(at));
  const conditions = new Map<string, Requirement>();
  for (const b of bindings) for (const c of b.conditions) conditions.set(`${c.at} ${printTerm(c.operand)}`, c);
  return {
    outcome: "solvable",
    reference: {
      opened,
      bindings,
      blocks: blocks.sort((a, b) => a.round - b.round || compareText(firstPath(a), firstPath(b))),
      forward: [...forward].sort(compareText),
      checks: checks.sort(compareText),
      conditions: [...conditions.values()].sort((a, b) => compareText(a.at, b.at)),
    },
  };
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

/**
 * Stage 3, determine (spec/stages.md): the reference determination at L0 or L1, or why there is none.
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
 * Every accepted dim and equality rule that binds nothing is a check, and so is every opened division's defining
 * equation (divisions.ts): a division's quotient and remainder are bound with its dividend, so the equation holds.
 *
 * A level cuts only the determination (spec/levels.md, What a level cuts): every operator and relation is evaluated
 * forward wherever what it reads is bound. When the rounds leave variables unbound, and an equation that defines
 * none reads one through a term above the level, the contract is beyond profile, needing that term's level. Else,
 * at L1, the Dulmage–Mendelsohn decomposition of the equations that define none and the unbound variables
 * (matching.ts) decides: a nonempty under-determined part is `undetermined`, with its variables free; with none,
 * the contract is beyond profile, needing L2. L0 can't tell the two apart: it is beyond profile, needing L1.
 *
 * @module
 */

import { openDivisions, systemTerms } from "./divisions.js";
import { BindingTimes, CONSTANTS_ONLY, Evaluator } from "./evaluate.js";
import { findWay, occurrences, requirementAt, stepRequirements, valuesDown, type Way } from "./invert.js";
import { underDetermined } from "./matching.js";
import { Membership } from "./membership.js";
import { compareText, type Path } from "./path.js";
import { LEVELS, type Level, levelRank, type Profile, withinProfile } from "./profile.js";
import { operatorLevel } from "./syntax.js";
import { printTerm, type Requirement, readsRelVariables, readsVariables, type System, type Term } from "./system.js";

/** An equation of the system: an accepted dim, whose given value equals its expression, or an equality rule. */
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
 * How a variable is bound: from an equation, by the way down from the side that holds it (invert.ts). A direct read,
 * or an equality rule with the variable alone on one side, has a way with no steps.
 */
export interface Binding {
  /** The variable bound. */
  readonly variable: string;
  /** The round that binds it: round 0 is the direct reads. */
  readonly round: number;
  /** The defining equation's path. */
  readonly at: Path;
  /** The defining equation. */
  readonly equation: Equation;
  /** The value the side holding the variable must take. */
  readonly source: Source;
  /** The way down from that side to the variable. */
  readonly way: Way;
  /** The determinacy conditions the inversion needs: the requirements over parameters, ordered by `at`. */
  readonly conditions: readonly Requirement[];
}

/**
 * The reference determination of a solvable contract (spec/format.md, The determination's outcome): at L0 and L1,
 * one case, with each variable's binding in round order, and the equations that define nothing.
 */
export interface ReferenceDetermination {
  /** Each variable's binding, by round, then by path. */
  readonly bindings: readonly Binding[];
  /**
   * The paths of the equations that define nothing, sorted: accepted dims, equality rules, and the defining equations
   * of opened divisions.
   */
  readonly checks: readonly Path[];
  /** The determinacy conditions of every binding, ordered by `at`, each once. */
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
      note(operatorLevel("if"), t.at, readsVariables(system, t));
      note(operatorLevel(t.cond.rel), t.cond.at, readsRelVariables(system, t.cond));
      for (const u of [t.cond.lhs, t.cond.rhs, t.then, t.else]) stuckTerms(system, u, level, unbound, out);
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
 * equations(system).map((e) => e.at); // ["contract.accepts.a[0]", "contract.accepts.a[1]", "contract.rules.after"]
 * ```
 */
export function equations(system: System): Equation[] {
  const dims: Equation[] = system.accepts.flatMap((s) =>
    s.dims.map((expr, index) => ({ kind: "dim", at: expr.at, shape: s.name, index, expr }) as const),
  );
  const rules: Equation[] = system.rules
    .filter((r) => r.rel.rel === "=")
    .map((r) => ({ kind: "rule", at: r.at, name: r.name, lhs: r.rel.lhs, rhs: r.rel.rhs }) as const);
  return [...dims, ...rules].sort((a, b) => compareText(a.at, b.at));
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
 * The variables an equation reads, through syms.
 *
 * @example
 * ```ts
 * equationReads(system, equations(system)[0]); // Set { "h" }, for `a: [(+ (* h tile) 2)]`
 * ```
 */
export function equationReads(system: System, e: Equation): Set<string> {
  return e.kind === "dim"
    ? readsVariables(system, e.expr)
    : readsRelVariables(system, { rel: "=", lhs: e.lhs, rhs: e.rhs, at: e.at });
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
    return { variable: x, round, at: e.at, equation: e, source: held.source, way, conditions };
  }
}

/**
 * Determines a contract at a profile within L1: the reference determination, `undetermined` with the variables
 * the accepted shapes never determine, or `beyond_profile` with what the contract needs, for information.
 *
 * @example
 * ```ts
 * determine(system, { level: "L1", extensions: [] });
 * // { outcome: "solvable", reference: { bindings: [{ variable: "b", round: 0, … }, …], checks: […], conditions: […] } }
 * ```
 */
export function determine(system: System, profile: Profile): Determination {
  const latent = system.variables.filter((v) => v.latent);
  if (latent.length > 0) {
    const needs: Profile = { level: maxLevel(profile.level, "L2"), extensions: ["latent"] };
    if (!withinProfile(needs, profile)) return { outcome: "beyond_profile", needs, at: latent[0]?.at };
  }
  const inverts = levelRank(profile.level) >= levelRank("L1");
  const inverter = new Inverter(system);
  const eqs = equations(system);
  const bound = new Map<string, Binding>();
  const defining = new Set<Path>();
  const variables = system.variables.map((v) => v.name);
  const bind = (b: Binding) => {
    bound.set(b.variable, b);
    defining.add(b.at);
  };

  // Round 0: direct reads, from the first accepted dim in path order.
  for (const e of eqs) {
    if (e.kind !== "dim" || e.expr.kind !== "var" || bound.has(e.expr.name)) continue;
    const b = inverter.defines(e, e.expr.name, new Set(), 0, true);
    if (b !== undefined) bind(b);
  }

  // A round binds each variable still unbound from the first equation in path order that defines it from the
  // variables bound before the round; L0's rounds take only equality rules with the variable alone on one side.
  const round = (n: number, alone: boolean): boolean => {
    const before = new Set(bound.keys());
    let any = false;
    for (const x of variables) {
      if (bound.has(x)) continue;
      for (const e of eqs) {
        if (defining.has(e.at) || (alone && e.kind !== "rule")) continue;
        const b = inverter.defines(e, x, before, n, alone);
        if (b === undefined) continue;
        bind(b);
        any = true;
        break;
      }
    }
    return any;
  };
  let next = 1;
  for (;;) {
    while (round(next, true)) next++;
    if (!inverts || !round(next, false)) break;
    next++;
  }

  const unbound = system.variables.filter((v) => !bound.has(v.name)).sort((a, b) => compareText(a.at, b.at));
  const first = unbound[0];
  if (first !== undefined) {
    const names = new Set(unbound.map((v) => v.name));
    const open = eqs.filter((e) => !defining.has(e.at));
    const stuck = stuckOn(system, profile, names, open);
    if (stuck !== undefined) return stuck;
    if (inverts) {
      const rows = open.map((e) => [...equationReads(system, e)].filter((v) => names.has(v)));
      const free = underDetermined(rows, [...names]);
      if (free.length > 0) return { outcome: "undetermined", free };
    }
    return { outcome: "beyond_profile", needs: { level: nextLevel(profile.level), extensions: [] }, at: first.at };
  }

  const bindings = [...bound.values()].sort((a, b) => a.round - b.round || compareText(a.at, b.at));
  const checks = [
    ...eqs.map((e) => e.at).filter((at) => !defining.has(at)),
    ...openDivisions(system, systemTerms(system)).divisions.map((d) => d.equation),
  ];
  const conditions = new Map<string, Requirement>();
  for (const b of bindings) for (const c of b.conditions) conditions.set(`${c.at} ${printTerm(c.operand)}`, c);
  return {
    outcome: "solvable",
    reference: {
      bindings,
      checks: checks.sort(compareText),
      conditions: [...conditions.values()].sort((a, b) => compareText(a.at, b.at)),
    },
  };
}

/**
 * Whether the rounds are stuck above the level: an equation that defines nothing reads a variable of `unbound`
 * through a term whose operator or relation is above the profile's level. Then the contract is beyond profile,
 * needing the highest such level, at the first such term in path order.
 */
function stuckOn(
  system: System,
  profile: Profile,
  unbound: ReadonlySet<string>,
  open: readonly Equation[],
): Determination | undefined {
  const stuck = new Map<Path, Stuck>();
  for (const e of open) for (const s of sides(e)) stuckTerms(system, s.side, profile.level, unbound, stuck);
  if (stuck.size === 0) return undefined;
  const level = [...stuck.values()].reduce<Level>((l, t) => maxLevel(l, t.level), profile.level);
  const at = [...stuck.values()]
    .filter((t) => t.level === level)
    .map((t) => t.at)
    .sort(compareText)[0];
  return { outcome: "beyond_profile", needs: { level, extensions: [] }, at };
}

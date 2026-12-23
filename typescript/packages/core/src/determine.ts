/**
 * Stage 3, determine (spec/stages.md): the reference determination at L0, or why there is none.
 *
 * L0 binds a variable only by a direct read or by an equality rule (spec/levels.md, L0), in rounds: round 0 reads
 * each variable from the first accepted dim, in path order, that is the variable alone; each later round binds each
 * variable still unbound from the first equality rule, in path order, that has it alone on one side and reads, on
 * the other, only constants, parameters and variables bound in earlier rounds. Every accepted dim and equality rule
 * that binds nothing is a check.
 *
 * A level cuts only the determination (spec/levels.md, What a level cuts): every operator and relation is evaluated
 * forward wherever what it reads is bound, so writing one above L0 never by itself puts a contract beyond L0. A
 * division's quotient and remainder are its forward values, bound with its dividend. L0 can't tell a contract that
 * the accepted shapes never determine from one that needs inversion: an unknown the rounds leave unbound puts the
 * contract beyond L0, needing L1, or, where an equation that binds nothing reads it through a term above the
 * level, the level that may invert, open or split that term (spec/format.md, The determination's outcome).
 *
 * @module
 */
import { compareText, type Path } from "./path.js";
import { type Level, levelRank, type Profile, withinProfile } from "./profile.js";
import { operatorLevel } from "./syntax.js";
import type { Rel, System, Term } from "./system.js";

/** How a variable is bound: by a direct read of an accepted dim, or by an equality rule. */
export type Binding =
  | {
      readonly kind: "dim";
      readonly variable: string;
      readonly round: number;
      /** The shape read. */
      readonly shape: string;
      /** The dim's index. */
      readonly index: number;
      /** The dim's path. */
      readonly at: Path;
    }
  | {
      readonly kind: "rule";
      readonly variable: string;
      readonly round: number;
      /** The rule's name. */
      readonly rule: string;
      /** The side the variable stands alone on; the other side gives its value. */
      readonly side: "lhs" | "rhs";
      /** The rule's path. */
      readonly at: Path;
    };

/** The reference determination of a solvable contract: each variable's binding, in round order. */
export interface ReferenceDetermination {
  /** Each variable's binding, by round, then by path. */
  readonly bindings: readonly Binding[];
}

/** Determine's outcome (spec/format.md, The determination's outcome). */
export type Determination =
  | { readonly outcome: "solvable"; readonly reference: ReferenceDetermination }
  | { readonly outcome: "undetermined"; readonly free: readonly string[] }
  | { readonly outcome: "beyond_profile"; readonly needs: Profile; readonly at: Path | undefined };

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

function maxLevel(a: Level, b: Level): Level {
  return levelRank(a) >= levelRank(b) ? a : b;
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
 * Determines a contract at a profile, which must be within L0: the reference determination, or `beyond_profile`
 * with what the contract needs, for information.
 *
 * @example
 * ```ts
 * determine(system, { level: "L0", extensions: [] });
 * // { outcome: "solvable", reference: { bindings: [{ kind: "dim", variable: "b", round: 0, … }, …] } }
 * ```
 */
export function determine(system: System, profile: Profile): Determination {
  const latent = system.variables.filter((v) => v.latent);
  if (latent.length > 0) {
    const needs: Profile = { level: maxLevel(profile.level, "L2"), extensions: ["latent"] };
    if (!withinProfile(needs, profile)) return { outcome: "beyond_profile", needs, at: latent[0]?.at };
  }

  const bound = new Map<string, Binding>();
  const isVariable = new Set(system.variables.map((v) => v.name));

  // Round 0: direct reads, from the first accepted dim in path order.
  const dims = system.accepts
    .flatMap((s) => s.dims.map((d, index) => ({ shape: s.name, index, term: d })))
    .sort((a, b) => compareText(a.term.at, b.term.at));
  for (const d of dims) {
    if (d.term.kind === "var" && isVariable.has(d.term.name) && !bound.has(d.term.name)) {
      bound.set(d.term.name, {
        kind: "dim",
        variable: d.term.name,
        round: 0,
        shape: d.shape,
        index: d.index,
        at: d.term.at,
      });
    }
  }

  // Later rounds: equality rules, each binding from variables bound in earlier rounds.
  const rules = system.rules.filter((r) => r.rel.rel === "=").sort((a, b) => compareText(a.at, b.at));
  const used = new Set<string>();
  for (let round = 1; ; round++) {
    const before = new Set(bound.keys());
    let any = false;
    for (const rule of rules) {
      if (used.has(rule.name)) continue;
      for (const side of ["lhs", "rhs"] as const) {
        const alone = rule.rel[side];
        const other = rule.rel[side === "lhs" ? "rhs" : "lhs"];
        if (alone.kind !== "var" || before.has(alone.name) || bound.has(alone.name)) continue;
        if (![...readsVariables(system, other)].every((v) => before.has(v))) continue;
        bound.set(alone.name, { kind: "rule", variable: alone.name, round, rule: rule.name, side, at: rule.at });
        used.add(rule.name);
        any = true;
        break;
      }
    }
    if (!any) break;
  }

  const unbound = system.variables.filter((v) => !bound.has(v.name)).sort((a, b) => compareText(a.at, b.at));
  const first = unbound[0];
  if (first !== undefined) return beyond(system, profile, new Set(unbound.map((v) => v.name)), first.at, used);
  const order = (b: Binding) => b.round;
  const bindings = [...bound.values()].sort((a, b) => order(a) - order(b) || compareText(a.at, b.at));
  return { outcome: "solvable", reference: { bindings } };
}

/**
 * The determination of a contract whose rounds leave `unbound` unbound: beyond L0, needing L1 or the highest level
 * of a term above the profile's level that an equation binding nothing (an accepted dim that isn't a variable
 * alone, or an equality rule not in `used`) reads one of them through, at the first such term in path order.
 */
function beyond(
  system: System,
  profile: Profile,
  unbound: ReadonlySet<string>,
  firstAt: Path,
  used: ReadonlySet<string>,
): Determination {
  const stuck = new Map<Path, Stuck>();
  for (const s of system.accepts) {
    for (const d of s.dims) if (d.kind !== "var") stuckTerms(system, d, profile.level, unbound, stuck);
  }
  for (const r of system.rules) {
    if (r.rel.rel !== "=" || used.has(r.name)) continue;
    for (const side of [r.rel.lhs, r.rel.rhs]) stuckTerms(system, side, profile.level, unbound, stuck);
  }
  const level = [...stuck.values()].reduce<Level>((l, t) => maxLevel(l, t.level), maxLevel(profile.level, "L1"));
  const at = [...stuck.values()]
    .filter((t) => t.level === level)
    .map((t) => t.at)
    .sort(compareText)[0];
  return { outcome: "beyond_profile", needs: { level, extensions: [] }, at: at ?? firstAt };
}

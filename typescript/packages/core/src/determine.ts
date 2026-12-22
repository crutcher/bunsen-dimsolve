/**
 * Stage 3, determine (spec/stages.md), at L0: the reference determination, or why there is none.
 *
 * L0 binds a variable only by a direct read or by an equality rule (spec/levels.md, L0), in rounds: round 0 reads
 * each variable from the first accepted dim, in path order, that is the variable alone; each later round binds each
 * variable still unbound from the first equality rule, in path order, that has it alone on one side and reads, on
 * the other, only constants, parameters and variables bound in earlier rounds. Every accepted dim and equality rule
 * that binds nothing is a check. L0 can't tell a contract that the accepted shapes never determine from one that
 * needs inversion: both are beyond its profile (spec/format.md, The determination's outcome).
 *
 * @module
 */
import { compareText, type Path } from "./path.js";
import { type Extension, type Level, levelRank, type Profile, withinProfile } from "./profile.js";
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
  const extensions: Extension[] = latent.length > 0 ? ["latent"] : [];
  const needs: Profile = { level: latent.length > 0 ? maxLevel(system.level, "L2") : system.level, extensions };
  if (!withinProfile(needs, profile)) {
    const at = levelRank(system.level) > levelRank(profile.level) ? system.levelAt : latent[0]?.at;
    return { outcome: "beyond_profile", needs, at };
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
  if (first !== undefined) {
    // L0 can't tell undetermined from what needs inversion: both are beyond it, needing L1 at least.
    return { outcome: "beyond_profile", needs: { level: maxLevel(needs.level, "L1"), extensions }, at: first.at };
  }
  const order = (b: Binding) => b.round;
  const bindings = [...bound.values()].sort((a, b) => order(a) - order(b) || compareText(a.at, b.at));
  return { outcome: "solvable", reference: { bindings } };
}

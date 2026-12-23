/**
 * The compile operation (spec/stages.md, The caller's operations): a resolved contract to its
 * {@link ProcessTemplate}, whose shared part is the signature, the determination and the complete template, with
 * what pruning leaves out marked.
 *
 * Pruning applies exactly the cover rule (spec/stages.md, prune), so this implementation guarantees `pruning`. The
 * determinacy conditions are those of the reference determination's inversions (determine.ts): none at L0, which
 * inverts nothing. This implementation keeps no strategy section: the reference determination is its plan, and
 * invoke runs it.
 *
 * @module
 */
import { type Determination, determine } from "./determine.js";
import type { Membership } from "./membership.js";
import { compareText } from "./path.js";
import type { Profile } from "./profile.js";
import type { ResolvedCase } from "./resolve.js";
import {
  type ParamDecl,
  printRel,
  printTerm,
  type Requirement,
  readsRelVariables,
  readsVariables,
  type System,
} from "./system.js";

/** The parameter domain as written (spec/format.md, The document): `signature`. */
export interface Signature {
  /** The parameters, with their memberships. */
  readonly params: readonly ParamDecl[];
  /** The names of the written rules over parameters alone that read a parameter, sorted. */
  readonly rules: readonly string[];
  /** The names of the declared requirements over parameters alone that read a parameter, sorted. */
  readonly requires: readonly string[];
}

/** A requirement of the complete template, marked when pruning leaves it out. */
export interface TemplateItem {
  /** The requirement. */
  readonly requirement: Requirement;
  /** Whether the cover rule leaves it out. */
  readonly pruned: boolean;
}

/** The complete template (spec/stages.md, The complete template), with prune's marks. */
export interface CompleteTemplate {
  /** The implied rules, checked at instantiate. */
  readonly implied: readonly TemplateItem[];
  /** The determinacy conditions, present only when the determination is `solvable`. */
  readonly determinacy: readonly TemplateItem[] | undefined;
  /** The call requirements, checked at invoke. */
  readonly call: readonly TemplateItem[];
}

/** A compiled contract: what compile gives, and instantiate takes. */
export interface ProcessTemplate {
  /** The profile it was compiled at. */
  readonly profile: Profile;
  /** The purified system. */
  readonly system: System;
  /** The signature. */
  readonly signature: Signature;
  /** The determination. */
  readonly determination: Determination;
  /** The complete template. */
  readonly template: CompleteTemplate;
}

/** Whether a written rule reads parameters and constants alone. */
export function ruleOverParams(system: System, name: string): boolean {
  const rule = system.rules.find((r) => r.name === name);
  return rule !== undefined && readsRelVariables(system, rule.rel).size === 0;
}

/**
 * The signature. The system keeps no rule or declared requirement over constants alone (resolve checks those), so
 * each one here that reads no variable reads a parameter.
 */
function signatureOf(system: System): Signature {
  const sorted = (names: string[]) => names.sort(compareText);
  return {
    params: system.params,
    rules: sorted(system.rules.filter((r) => readsRelVariables(system, r.rel).size === 0).map((r) => r.name)),
    requires: sorted(
      system.requires
        .filter((q) => {
          const reads = readsVariables(system, q.term);
          for (const w of q.when) readsRelVariables(system, w, reads);
          return reads.size === 0;
        })
        .map((q) => q.name),
    ),
  };
}

/** A requirement in the cover rule's terms: its operand and guards printed. */
interface Cover {
  readonly operand: string;
  readonly guards: readonly string[];
  readonly membership: Membership;
}

function asCover(r: Requirement): Cover {
  return { operand: printTerm(r.operand), guards: r.guards.map(printRel), membership: r.membership };
}

/** Whether A covers B (spec/stages.md, prune, The cover rule). */
function covers(a: Cover, b: Cover): boolean {
  return a.operand === b.operand && a.guards.every((g) => b.guards.includes(g)) && a.membership.within(b.membership);
}

/**
 * Marks what the cover rule leaves out: the implied rules, then the determinacy conditions, then the call
 * requirements, each list in the order of `at`. Each is left out when a parameter's or a variable's membership, a
 * declared requirement, or a requirement already kept covers it.
 */
function prune(system: System, lists: readonly (readonly Requirement[])[]): TemplateItem[][] {
  const kept: Cover[] = [
    ...system.params.map((p) => ({ operand: p.name, guards: [], membership: p.membership })),
    ...system.variables.map((v) => ({ operand: v.name, guards: [], membership: v.membership })),
    ...system.requires.map((q) => ({
      operand: printTerm(q.term),
      guards: q.when.map(printRel),
      membership: q.membership,
    })),
  ];
  return lists.map((list) =>
    list.map((requirement) => {
      const c = asCover(requirement);
      const pruned = kept.some((k) => covers(k, c));
      if (!pruned) kept.push(c);
      return { requirement, pruned };
    }),
  );
}

/**
 * Compiles a resolved contract at a profile within L1: its signature, determination and complete template.
 *
 * @example
 * ```ts
 * const t = compile(resolved, { level: "L0", extensions: [] });
 * t.determination.outcome; // "solvable"
 * t.template.call.map((i) => [i.requirement.at, i.pruned]); // [["contract.yields.y[0]", true], …]
 * ```
 */
export function compile(resolved: ResolvedCase, profile: Profile): ProcessTemplate {
  const system = resolved.system;
  const determination = determine(system, profile);
  const solvable = determination.outcome === "solvable";
  const determinacy = determination.outcome === "solvable" ? determination.reference.conditions : [];
  const [implied = [], det = [], call = []] = prune(system, [system.implied, determinacy, system.call]);
  return {
    profile,
    system,
    signature: signatureOf(system),
    determination,
    template: { implied, determinacy: solvable ? det : undefined, call },
  };
}

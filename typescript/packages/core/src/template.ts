/**
 * The compile operation (spec/stages.md, The caller's operations): a resolved contract to its
 * {@link ProcessTemplate}, whose shared part is the signature, the determination and the complete template, with
 * what pruning leaves out marked.
 *
 * Pruning applies exactly the cover rule (spec/stages.md, prune), so this implementation guarantees `pruning`. The
 * determinacy conditions are those of the reference determination's inversions, and its block conditions
 * (determine.ts): none at L0, which inverts nothing. From L4, each made after a split has its case's guards as its
 * `when`, which the cover rule reads as its guards. Pruning leaves out no block condition. With `latent`, each sealed
 * node's existence condition joins the implied rules, where its value is known at instantiate, or else the call
 * requirements, in the order of `at`, and is pruned with them.
 *
 * Compile takes a target config, and plans each strategy it selects (strategy.ts): the template keeps their
 * sections, beside its shared part. The default config is the reference strategy alone, whose plan is the reference
 * determination.
 *
 * @module
 */
import { type Block, type Determination, determine, type ExistenceCondition, firstPath } from "./determine.js";
import type { Membership } from "./membership.js";
import { compareText } from "./path.js";
import type { Profile } from "./profile.js";
import type { ResolvedCase } from "./resolve.js";
import { DEFAULT_TARGET, planSections, type TargetConfig, type TemplateSection } from "./strategy.js";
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
  /** What the item is: a requirement. */
  readonly kind: "requirement";
  /** The requirement. */
  readonly requirement: Requirement;
  /** Whether the cover rule leaves it out. */
  readonly pruned: boolean;
  /**
   * With `latent`, the existence condition it is, an implied rule or a call requirement, whose value is its sealed
   * node's (spec/levels.md, `latent`); `undefined` for any other requirement.
   */
  readonly existence: ExistenceCondition | undefined;
}

/** A block condition of the complete template (spec/levels.md, L2): a block over parameters, which must be nonsingular. */
export interface BlockConditionItem {
  /** What the item is: a block condition. */
  readonly kind: "block";
  /** The block. */
  readonly block: Block;
}

/** A determinacy condition of the complete template: an inversion's requirement, or a block condition. */
export type DeterminacyItem = TemplateItem | BlockConditionItem;

/** The path a determinacy condition is ordered by: a requirement's `at`, or a block's first equation's path. */
export function determinacyAt(i: DeterminacyItem): string {
  return i.kind === "block" ? firstPath(i.block) : i.requirement.at;
}

/** The complete template (spec/stages.md, The complete template), with prune's marks. */
export interface CompleteTemplate {
  /** The implied rules, checked at instantiate. */
  readonly implied: readonly TemplateItem[];
  /**
   * The determinacy conditions, requirements and block conditions, ordered by `at`, a block by its first equation's
   * path; present only when the determination is `solvable`.
   */
  readonly determinacy: readonly DeterminacyItem[] | undefined;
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
  /** The target config it was compiled for. */
  readonly target: TargetConfig;
  /**
   * The strategy sections, in the target's order: under `select: first`, the first sufficient strategy's; under
   * `all`, every sufficient one's. None when the determination is not `solvable`.
   */
  readonly sections: readonly TemplateSection[];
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
function prune(
  system: System,
  lists: readonly (readonly { requirement: Requirement; existence: ExistenceCondition | undefined }[])[],
): TemplateItem[][] {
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
    list.map(({ requirement, existence }) => {
      const c = asCover(requirement);
      const pruned = kept.some((k) => covers(k, c));
      if (!pruned) kept.push(c);
      return { kind: "requirement", requirement, pruned, existence } as const;
    }),
  );
}

/**
 * Compiles a resolved contract at a profile within L5 with `latent`, for a target config: its signature, determination and
 * complete template, and the sections of the strategies the target selects.
 *
 * @example
 * ```ts
 * const t = compile(resolved, { level: "L0", extensions: [] });
 * t.determination.outcome; // "solvable"
 * t.template.call.map((i) => [i.requirement.at, i.pruned]); // [["yields.y[0]", true], …]
 * t.sections; // [{ strategy: "reference" }]
 * compile(resolved, L2, { strategies: [strategy("factored")], select: "first" }).sections[0]?.strategy; // "factored"
 * ```
 */
export function compile(
  resolved: ResolvedCase,
  profile: Profile,
  target: TargetConfig = DEFAULT_TARGET,
): ProcessTemplate {
  const system = resolved.system;
  const determination = determine(system, profile);
  const solvable = determination.outcome === "solvable";
  const determinacy = determination.outcome === "solvable" ? determination.reference.conditions : [];
  // With `latent`, each existence condition joins the implied rules where its value is known at instantiate, and the
  // call requirements otherwise; each list stays in the order of `at`, a stable sort.
  const existence = determination.outcome === "solvable" ? determination.reference.existence : [];
  const plain = (rs: readonly Requirement[]) => rs.map((requirement) => ({ requirement, existence: undefined }));
  const withExistence = (rs: readonly Requirement[], call: boolean) =>
    [
      ...plain(rs),
      ...existence
        .filter((e) => (e.time === "call") === call)
        .map((e) => ({ requirement: e.requirement, existence: e })),
    ].sort((a, b) => compareText(a.requirement.at, b.requirement.at));
  const [implied = [], det = [], call = []] = prune(system, [
    withExistence(system.implied, false),
    plain(determinacy),
    withExistence(system.call, true),
  ]);
  const blocks: BlockConditionItem[] =
    determination.outcome === "solvable"
      ? determination.reference.blockConditions.map((block) => ({ kind: "block", block }))
      : [];
  const conditions = [...det, ...blocks].sort((a, b) => compareText(determinacyAt(a), determinacyAt(b)));
  return {
    profile,
    system,
    signature: signatureOf(system),
    determination,
    template: { implied, determinacy: solvable ? conditions : undefined, call },
    target,
    sections: planSections(determination, target),
  };
}

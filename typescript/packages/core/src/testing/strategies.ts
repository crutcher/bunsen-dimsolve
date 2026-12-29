/**
 * The law that every strategy agrees (spec/stages.md, The caller's operations; rule 5), as a check over one resolved
 * case, shared by the generated law (strategy.test.ts) and the corpus law (the command line's tests). Test-only.
 *
 * {@link strategiesAgree} compares, for one case:
 *
 * - **the written result** under each of {@link TARGETS} with the reference strategy's: every stage's outcome, each
 *   accepted call's witness and shapes, and, since this implementation guarantees `diagnostics`, every report;
 * - **each section's own outcome**, for each instance and each call, under a template compiled with every strategy
 *   (`select: all`): the same outcome as the reference strategy's, the same witness and shapes; a `factored`
 *   section's failures exactly the reference's; a `fast-reject` rejection bare, and its rerun the reference's
 *   failures exactly.
 *
 * @module
 */
import { isVariableKey } from "../divisions.js";
import type { ProcessInstance } from "../instantiate.js";
import { instantiate } from "../instantiate.js";
import { invoke, invokeSection, reportByReference, type SectionOutcome } from "../invoke.js";
import type { Profile } from "../profile.js";
import type { Rat } from "../rational.js";
import type { ResolvedCase } from "../resolve.js";
import { runResolved, writeYaml } from "../result.js";
import { DEFAULT_TARGET, REFERENCE_SECTION, strategy, type TargetConfig, targetLabel } from "../strategy.js";
import { compile } from "../template.js";

/** Every target config the laws run: each strategy alone, and all three under `select: all`, in two orders. */
export const TARGETS: readonly TargetConfig[] = [
  DEFAULT_TARGET,
  { strategies: [strategy("factored")], select: "first" },
  { strategies: [strategy("fast-reject")], select: "first" },
  { strategies: [strategy("reference"), strategy("factored"), strategy("fast-reject")], select: "all" },
  { strategies: [strategy("fast-reject"), strategy("factored"), strategy("reference")], select: "all" },
];

const ALL: TargetConfig = TARGETS[3] as TargetConfig;
const FAST: TargetConfig = TARGETS[2] as TargetConfig;

/** What the checks met, so that a law can show its interesting cases occur. */
export interface StrategyCounts {
  /** Instances instantiated. */
  instances: number;
  /** Instances unsolvable because a block the factored plan holds is singular at instantiate. */
  singularAtInstantiate: number;
  /** Calls run. */
  calls: number;
  /** Calls accepted. */
  accepted: number;
  /** Calls rejected. */
  rejected: number;
  /** Block solves by a factor, at a call. */
  factored: number;
  /** Those whose rests read a tainted value. */
  factoredTainted: number;
  /** Those with a variable past the bound. */
  factoredBound: number;
  /** Those with a rest with no value. */
  factoredNoValue: number;
  /** Block solves by elimination, at a call, under a factored or fast-reject section. */
  eliminated: number;
  /** Bare rejections, from fast-reject. */
  bare: number;
  /** Calls whose determination has a block holding a quotient or a remainder (L3). */
  partBlocks: number;
  /** Calls whose determination binds a division with its dividend. */
  forwardDivisions: number;
  /** Calls whose determination is split into cases (L4). */
  split: number;
  /** Calls accepted by one case of several. */
  splitAccepted: number;
  /** Calls rejected because several cases hold: `determinacy` at a piecewise term. */
  ambiguous: number;
  /** Calls rejected with a `cases` failure: no case holds, and none of their failures is shared. */
  noCase: number;
  /** Calls whose determination inverts a power, by a root or a log (L5). */
  powers: number;
  /** Calls rejected with an `inverse` failure: a power that must take a value with no exact root or log. */
  inverse: number;
  /** Calls whose determination seals a node over internal variables (`latent`). */
  sealed: number;
  /** Calls rejected by a sealed node's existence condition: a `membership` failure at its path. */
  existence: number;
}

/** Counts, all zero. */
export function noCounts(): StrategyCounts {
  return {
    instances: 0,
    singularAtInstantiate: 0,
    calls: 0,
    accepted: 0,
    rejected: 0,
    factored: 0,
    factoredTainted: 0,
    factoredBound: 0,
    factoredNoValue: 0,
    eliminated: 0,
    bare: 0,
    partBlocks: 0,
    forwardDivisions: 0,
    split: 0,
    splitAccepted: 0,
    ambiguous: 0,
    noCase: 0,
    powers: 0,
    inverse: 0,
    sealed: 0,
    existence: 0,
  };
}

/** An outcome as text, for comparison: the outcome, and the witness and shapes, or the failures and what they fix. */
function show(o: SectionOutcome): string {
  if (o.outcome === "accepted") {
    const w = [...o.solution.witness].map(([k, v]) => `${k}=${v}`).join(" ");
    const s = [...o.solution.shapes].map(([k, v]) => `${k}=[${v.join(",")}]`).join(" ");
    return `accepted ${w} | ${s}`;
  }
  if (o.failures === undefined) return "rejected (bare)";
  const failures = o.failures.map((f) => `${f.check} ${f.at}${f.value === undefined ? "" : ` ${f.value}`}`).join("; ");
  const fixed =
    o.cases === undefined
      ? ""
      : ` | forced ${[...o.cases.forced].map(([k, v]) => `${k}=${v}`).join(" ")}; inadmissible ${o.cases.inadmissible.join(" ")}`;
  return `rejected ${failures}${fixed}`;
}

/** The outcome alone: `accepted` with its witness and shapes, or `rejected`. */
function outcomeOf(o: SectionOutcome): string {
  return o.outcome === "accepted" ? show(o) : "rejected";
}

/**
 * Each instance's parameter values, by name, as the result names them: `undefined` for the implicit one. An invalid
 * instance has none, and is left out.
 */
function instanceValues(r: ResolvedCase): Map<string | undefined, Map<string, Rat>> {
  const out = new Map<string | undefined, Map<string, Rat>>();
  if (r.instances === undefined) out.set(undefined, new Map());
  for (const i of r.instances ?? []) {
    if (i.kind === "values") out.set(i.name, new Map([...i.values].map(([k, v]) => [k, v.value])));
  }
  return out;
}

/**
 * Checks that every strategy agrees on a resolved case at a profile, and gives each disagreement, as text; none
 * when they agree. `counts` is added to.
 *
 * @example
 * ```ts
 * strategiesAgree(resolvedCase(text), { level: "L2", extensions: [] }, noCounts()); // []
 * ```
 */
export function strategiesAgree(r: ResolvedCase, profile: Profile, counts: StrategyCounts): string[] {
  const out: string[] = [];
  const reference = writeYaml(runResolved(r, profile, DEFAULT_TARGET));
  for (const t of TARGETS.slice(1)) {
    const written = writeYaml(runResolved(r, profile, t));
    if (written !== reference) out.push(`${targetLabel(t)} writes\n${written}\nthe reference writes\n${reference}`);
  }

  const all = compile(r, profile, ALL);
  const fast = compile(r, profile, FAST);
  if (all.determination.outcome !== "solvable") return out;
  const conditioned = new Set(
    all.sections.flatMap((s) => (s.strategy === "reference" ? [] : s.plan.blocks.filter((k) => k.condition))),
  );
  const instances = new Map<string | undefined, { all: ProcessInstance; fast: ProcessInstance }>();
  for (const [name, values] of instanceValues(r)) {
    const a = instantiate(all, values);
    const f = instantiate(fast, values);
    if (a.outcome !== f.outcome) out.push(`instance ${name}: ${a.outcome} under all, ${f.outcome} under fast-reject`);
    if (a.outcome === "unsolvable" && [...conditioned].some((k) => k.unknowns.some((v) => a.free.includes(v))))
      counts.singularAtInstantiate++;
    if (a.outcome !== "instantiated" || f.outcome !== "instantiated") continue;
    counts.instances++;
    instances.set(name, { all: a.instance, fast: f.instance });
  }

  for (const inv of r.invocations) {
    const inst = instances.get(inv.instance);
    if (inst === undefined) continue;
    counts.calls++;
    const cases = all.determination.reference.cases;
    if (cases.some((c) => c.blocks.some((k) => k.unknowns.some((u) => !isVariableKey(u))))) counts.partBlocks++;
    if (cases.some((c) => c.forward.length > 0)) counts.forwardDivisions++;
    const split = cases.length > 1;
    if (split) counts.split++;
    if (cases.some((c) => c.bindings.some((b) => b.way.steps.some((x) => x.node.op === "$pow")))) counts.powers++;
    const sealedAt = new Set(cases.flatMap((c) => c.sealed.map((x) => x.path)));
    if (sealedAt.size > 0) counts.sealed++;
    const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
    const ref = invokeSection(inst.all, REFERENCE_SECTION, shapes);
    if (ref.outcome === "accepted") counts.accepted++;
    else counts.rejected++;
    if (split && ref.outcome === "accepted") counts.splitAccepted++;
    if (split && ref.outcome === "rejected" && ref.failures?.some((f) => f.check === "cases")) counts.noCase++;
    if (ref.outcome === "rejected" && ref.failures?.some((f) => f.check === "inverse")) counts.inverse++;
    if (ref.outcome === "rejected" && ref.failures?.some((f) => f.check === "membership" && sealedAt.has(f.at))) {
      counts.existence++;
    }
    const parted = new Set(cases.flatMap((c) => c.choices.map((x) => x.term)));
    if (ref.outcome === "rejected" && ref.failures?.some((f) => f.check === "determinacy" && parted.has(f.at))) {
      counts.ambiguous++;
    }
    for (const s of inst.all.sections) {
      const o = invokeSection(inst.all, s, shapes, (t) => {
        if (s.strategy === "reference") return;
        if (!t.factored) {
          counts.eliminated++;
          return;
        }
        counts.factored++;
        if (t.tainted) counts.factoredTainted++;
        if (t.result === "bound") counts.factoredBound++;
        if (t.result === "no-value") counts.factoredNoValue++;
      });
      const at = `call ${inv.name}, ${s.strategy}`;
      if (outcomeOf(o) !== outcomeOf(ref)) out.push(`${at}: ${show(o)}; the reference: ${show(ref)}`);
      if (s.strategy === "fast-reject") {
        if (o.outcome === "rejected" && o.failures !== undefined) out.push(`${at}: a rejection with failures`);
        if (o.outcome === "rejected") counts.bare++;
      } else if (show(o) !== show(ref)) {
        out.push(`${at}: reports ${show(o)}; the reference: ${show(ref)}`);
      }
    }
    // A fast-reject rejection, run again: exactly the reference strategy's report.
    const rerun = invoke(inst.fast, shapes);
    if (show(rerun) !== show(ref)) out.push(`call ${inv.name}, rerun: ${show(rerun)}; the reference: ${show(ref)}`);
    const direct = reportByReference(inst.fast, shapes);
    if (show(direct) !== show(ref)) out.push(`call ${inv.name}, reportByReference: ${show(direct)}`);
  }
  return out;
}

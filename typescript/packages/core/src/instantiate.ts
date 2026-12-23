/**
 * Stage 6, instantiate (spec/stages.md): a {@link ProcessTemplate} and parameter values to a
 * {@link ProcessInstance}, or the outcome that says why there is none.
 *
 * The parameter values are checked against the parameter domain, in the spec's order: the parameters'
 * memberships, by name; the written rules in the signature, by name; the declared requirements in the signature, by
 * name; then every implied rule, none left out by pruning, by path. Name order is sorted by code point. A rule or a
 * declared requirement over constants alone was checked at resolve, and is not checked again. The first check that
 * fails is the refusal. A check whose terms have no value is passed over: an implied rule inside them fails, and is
 * reported. At L0 there are no determinacy conditions and no quotients, so an instance is never undetermined or
 * vacuous.
 *
 * @module
 */
import { Evaluator } from "./evaluate.js";
import { compareText, type Path } from "./path.js";
import type { Rat } from "./rational.js";
import type { ProcessTemplate } from "./template.js";

/** A template with its parameter values, checked: what invoke runs. */
export interface ProcessInstance {
  /** The template it was instantiated from. */
  readonly template: ProcessTemplate;
  /** Its parameter values. */
  readonly params: ReadonlyMap<string, Rat>;
}

/** An instance's outcome (spec/format.md, An instance's outcome). */
export type InstanceOutcome =
  | { readonly outcome: "instantiated"; readonly instance: ProcessInstance }
  | { readonly outcome: "refused"; readonly check: "membership"; readonly at: Path; readonly value: Rat }
  | { readonly outcome: "refused"; readonly check: "rule"; readonly at: Path }
  | { readonly outcome: "undetermined"; readonly free: readonly string[] }
  | { readonly outcome: "vacuous"; readonly at: Path | undefined };

/**
 * Instantiates a template with parameter values, one for each parameter.
 *
 * @example
 * ```ts
 * instantiate(template, new Map([["tile", Rat.of(0n)]]));
 * // { outcome: "refused", check: "membership", at: "$values.tile", value: 0 }
 * ```
 */
export function instantiate(template: ProcessTemplate, params: ReadonlyMap<string, Rat>): InstanceOutcome {
  const system = template.system;
  const byName = <T extends { name: string }>(xs: readonly T[]) => [...xs].sort((a, b) => compareText(a.name, b.name));

  for (const p of byName(system.params)) {
    const v = params.get(p.name);
    if (v !== undefined && !p.membership.contains(v)) {
      return { outcome: "refused", check: "membership", at: `$values.${p.name}`, value: v };
    }
  }

  const ev = new Evaluator(system, { param: (n) => params.get(n), variable: () => undefined });
  const signatureRules = new Set(template.signature.rules);
  for (const rule of byName(system.rules)) {
    if (signatureRules.has(rule.name) && ev.rel(rule.rel) === false) {
      return { outcome: "refused", check: "rule", at: rule.at };
    }
  }

  const signatureRequires = new Set(template.signature.requires);
  for (const q of byName(system.requires)) {
    if (!signatureRequires.has(q.name)) continue;
    if (!q.when.every((w) => ev.rel(w) === true)) continue;
    const v = ev.term(q.term);
    if (v !== undefined && !q.membership.contains(v)) {
      return { outcome: "refused", check: "membership", at: q.at, value: v };
    }
  }

  for (const { requirement: r } of template.template.implied) {
    if (!r.guards.every((g) => ev.rel(g) === true)) continue;
    const v = ev.term(r.operand);
    if (v !== undefined && !r.membership.contains(v)) {
      return { outcome: "refused", check: "membership", at: r.at, value: v };
    }
  }

  return { outcome: "instantiated", instance: { template, params } };
}

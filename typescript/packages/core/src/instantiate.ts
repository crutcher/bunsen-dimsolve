/**
 * Stage 6, instantiate (spec/stages.md): a {@link ProcessTemplate} and parameter values to a
 * {@link ProcessInstance}, or the outcome that says why there is none. The outcome's class, `instantiated`,
 * `invalid`, `refused` or `unsolvable`, is strict; what the others hold is the instance's report.
 *
 * Values that break the format are `invalid`: a parameter missing or unknown (`given_mismatch`, at `$values`, or at
 * `$values.<name>`), or a value past the bound (`bound`, at `$values.<name>`). A case's instance with problems of its
 * own is invalid before it gets here (read.ts, resolve.ts), with the problems at its paths in the case.
 *
 * Legal values are checked against the parameter domain, in the spec's order: the parameters'
 * memberships, by name; the written rules in the signature, by name; the declared requirements in the signature, by
 * name; then every implied rule, none left out by pruning, existence conditions over parameters among them (with
 * `latent`, evaluated on their sealed nodes' values), and the bound of every parameter-time node, by path, a node's
 * bound first. Name order is sorted by code point. A rule or a declared requirement over constants alone was
 * checked at resolve, and is not checked again. The first check that fails is the refusal. A check whose terms have
 * no value is passed over: an implied rule or a bound inside them fails, and is reported.
 *
 * Then the determination's cases (determine.ts) are settled on the values. A case with a guard over parameters that
 * is false is dropped (spec/levels.md, L4). In each case left, its inversions and blocks are settled: when a
 * determinacy condition fails, or a block condition's block is singular, the instance is unsolvable, with the public
 * variables whose defining equation or block needs it free, in every such case, and those defined from them, directly
 * or not, through a division's quotient and remainder too, which are never named free. A guard read at the call
 * drops no case here, so the conditions of its case are checked. Else a case in which a quotient whose divisor is
 * solved for must take the value 0, with its numerator known here too, holds for no input, and is dropped; when
 * every case is, the instance is refused as vacuous, at the first case's first such quotient in path order. Over a
 * numerator read at the call, the call decides, since `0 / h` is 0 for every `h`. Each case is settled over its own
 * opened system (divisions.ts). The instance keeps the cases left.
 *
 * These checks are shared by every strategy. An instantiated instance then gets a section for each of its template's
 * (strategy.ts): a factored strategy factors its blocks here.
 *
 * @module
 */
import { boundChecks, boundTime } from "./bound.js";
import { type DeterminedCase, equationReads } from "./determine.js";
import { isVariableKey } from "./divisions.js";
import { BindingTimes, type Env, Evaluator } from "./evaluate.js";
import { valuesDown } from "./invert.js";
import { compareText, type Path, VALUES, valuesPath } from "./path.js";
import { type Problem, type StageProblem, sortProblems } from "./problems.js";
import type { Rat } from "./rational.js";
import { type InstanceSection, instantiateSections } from "./strategy.js";
import { readsVariables, type Term } from "./system.js";
import type { ProcessTemplate } from "./template.js";

/** A template with its parameter values, checked: what invoke runs. */
export interface ProcessInstance {
  /** The template it was instantiated from. */
  readonly template: ProcessTemplate;
  /** Its parameter values. */
  readonly params: ReadonlyMap<string, Rat>;
  /**
   * The cases of its template's determination that its values leave, in case order: none with a guard over
   * parameters that is false, nor one that holds for no input (spec/levels.md, L4). Empty when the determination is
   * not `solvable`.
   */
  readonly cases: readonly DeterminedCase[];
  /** A section for each of its template's sections, in the same order. */
  readonly sections: readonly InstanceSection[];
}

/**
 * An instance's outcome (spec/format.md, An instance's outcome): its class, `outcome`, and its report.
 *
 * - `invalid`: the values break the format; `problems`, ordered by path then code.
 * - `refused`: legal values that the contract rules out; `check` says which check: a membership, with the value
 *   that breaks it, a written rule, a term past the bound, or `vacuous`, when no input can be accepted, with `at`,
 *   for information only, the quotient that must be nonzero, when there is one.
 * - `unsolvable`: legal values, consistent with the contract, under which the accepted shapes don't determine every
 *   variable; `free`, the public variables left free, sorted.
 */
export type InstanceOutcome =
  | { readonly outcome: "instantiated"; readonly instance: ProcessInstance }
  | { readonly outcome: "invalid"; readonly problems: readonly StageProblem[] }
  | { readonly outcome: "refused"; readonly check: "membership"; readonly at: Path; readonly value: Rat }
  | { readonly outcome: "refused"; readonly check: "rule"; readonly at: Path }
  | { readonly outcome: "refused"; readonly check: "bound"; readonly at: Path }
  | { readonly outcome: "refused"; readonly check: "vacuous"; readonly at: Path | undefined }
  | { readonly outcome: "unsolvable"; readonly free: readonly string[] };

/**
 * The problems of caller values that break the format, ordered by path then code: a parameter missing, at
 * `$values`, or unknown, at `$values.<name>` (`given_mismatch`), and a value past the bound (`bound`).
 *
 * @example
 * ```ts
 * valueProblems(template.system, new Map([["tlie", Rat.of(4n)]]));
 * // [{ at: "$values", code: "given_mismatch", … }, { at: "$values.tlie", code: "given_mismatch", … }]
 * ```
 */
export function valueProblems(system: ProcessTemplate["system"], params: ReadonlyMap<string, Rat>): Problem[] {
  const names = new Set(system.params.map((p) => p.name));
  const out: Problem[] = [];
  for (const [name, v] of params) {
    if (!names.has(name))
      out.push({ at: valuesPath(name), code: "given_mismatch", message: `'${name}' is not a parameter` });
    else if (!v.isBounded()) out.push({ at: valuesPath(name), code: "bound", message: `${v} is past the bound` });
  }
  if ([...names].some((n) => !params.has(n))) {
    out.push({ at: VALUES, code: "given_mismatch", message: "the values don't give every parameter" });
  }
  return sortProblems(out);
}

/**
 * Instantiates a template with parameter values, one for each parameter: values that break the format, a parameter
 * missing or unknown, or a value past the bound, are `invalid` ({@link valueProblems}).
 *
 * @example
 * ```ts
 * instantiate(template, new Map([["tile", Rat.of(0n)]]));
 * // { outcome: "refused", check: "membership", at: "$values.tile", value: 0 }
 * instantiate(template, new Map());
 * // { outcome: "invalid", problems: [{ at: "$values", code: "given_mismatch", … }] }
 * ```
 */
export function instantiate(template: ProcessTemplate, params: ReadonlyMap<string, Rat>): InstanceOutcome {
  const system = template.system;
  const problems = valueProblems(system, params);
  if (problems.length > 0) return { outcome: "invalid", problems };
  const byName = <T extends { name: string }>(xs: readonly T[]) => [...xs].sort((a, b) => compareText(a.name, b.name));

  for (const p of byName(system.params)) {
    const v = params.get(p.name);
    if (v !== undefined && !p.membership.contains(v)) {
      return { outcome: "refused", check: "membership", at: valuesPath(p.name), value: v };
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

  // The implied rules and the bounds of the parameter-time nodes, together in term-path order, a node's bound before
  // a rule at the same path: a check whose terms have no value is passed over.
  const times = new BindingTimes(system);
  const checks: { at: Path; bound: boolean; check: () => InstanceOutcome | undefined }[] = [];
  for (const b of boundChecks(system)) {
    if (boundTime(b, times) !== "parameter") continue;
    checks.push({
      at: b.at,
      bound: true,
      check: () =>
        b.guards.every((g) => ev.rel(g) === true) && ev.pastBound(b.node)
          ? { outcome: "refused", check: "bound", at: b.at }
          : undefined,
    });
  }
  for (const { requirement: r, existence } of template.template.implied) {
    checks.push({
      at: r.at,
      bound: false,
      check: () => {
        if (!r.guards.every((g) => ev.rel(g) === true)) return undefined;
        // An existence condition's value is its sealed node's, which its case's system gives (spec/levels.md, `latent`).
        const v =
          existence === undefined
            ? ev.term(r.operand)
            : new Evaluator(existence.system, { param: (n) => params.get(n), variable: () => undefined }).term(
                existence.value,
              );
        return v !== undefined && !r.membership.contains(v)
          ? { outcome: "refused", check: "membership", at: r.at, value: v }
          : undefined;
      },
    });
  }
  checks.sort((a, b) => compareText(a.at, b.at) || Number(b.bound) - Number(a.bound));
  for (const c of checks) {
    const refused = c.check();
    if (refused !== undefined) return refused;
  }

  // The determination's cases, each over its own opened system (divisions.ts), which the rest reads.
  const env = { param: (n: string) => params.get(n), variable: () => undefined };
  const settled = settle(template, env);
  if ("outcome" in settled) return settled;
  return {
    outcome: "instantiated",
    instance: {
      template,
      params,
      cases: settled.cases,
      sections: instantiateSections(settled.cases, template.sections, env),
    },
  };
}

/**
 * Settles the determination's cases on the parameter values (spec/stages.md, instantiate, steps 2 to 4): drops each
 * case with a guard over parameters that is false; then `unsolvable` when a determinacy condition fails in a case
 * left, with the union of the public variables each such case leaves free; else drops each case in which a quotient
 * must take the value 0 over a numerator known here, and refuses the instance as `vacuous` when every case is
 * dropped; else gives the cases left, in case order.
 */
function settle(template: ProcessTemplate, env: Env): InstanceOutcome | { cases: readonly DeterminedCase[] } {
  const d = template.determination;
  if (d.outcome !== "solvable") return { cases: [] };
  const left = d.reference.cases.flatMap((c) => {
    const ev = new Evaluator(c.opened, env);
    return c.guards.every((g) => g.time !== "parameter" || ev.rel(g.check) !== false) ? [{ c, ev }] : [];
  });

  // The determinacy conditions of every case left, none left out by pruning: the variables left free are those of
  // every case in which one fails.
  const free = new Set<string>();
  for (const { c, ev } of left) for (const v of freeIn(c, ev)) free.add(v);
  if (free.size > 0) {
    // A quotient or a remainder is never free, nor is an internal variable: `free` names public variables
    // (spec/format.md, An instance's outcome).
    const internal = new Set(template.system.variables.filter((v) => v.witness === "internal").map((v) => v.name));
    return {
      outcome: "unsolvable",
      free: [...free].filter((k) => isVariableKey(k) && !internal.has(k)).sort(compareText),
    };
  }

  // A case in which a quotient must take the value 0, over a numerator known here, holds for no input, and is
  // dropped. A refusal is reported at the first case's first such quotient.
  const vacuous: Path[] = [];
  const cases: DeterminedCase[] = [];
  for (const { c, ev } of left) {
    const at = vacuousIn(c, ev);
    vacuous.push(...at);
    if (at.length === 0) cases.push(c);
  }
  if (cases.length === 0) return { outcome: "refused", check: "vacuous", at: vacuous[0] };
  return { cases };
}

/**
 * The unknowns a case leaves free under the parameter values: those whose defining equation or block needs a
 * determinacy condition that fails, and those defined from them, directly or not, through a division bound with its
 * dividend too.
 */
function freeIn(c: DeterminedCase, ev: Evaluator): Set<string> {
  const system = c.opened;
  const free = new Set(
    c.bindings
      .filter((b) =>
        b.conditions.some((r) => {
          const v = ev.term(r.operand);
          return v !== undefined && !r.membership.contains(v);
        }),
      )
      .map((b) => b.unknown),
  );
  for (const k of c.blocks) {
    if (!k.condition) continue;
    // The block is singular where its determinant's numerator is 0. That numerator reads parameters alone; a term
    // with no value fails an implied rule or a bound, which refused the instance before this, or a requirement
    // guarded at the call, which fails there.
    const det = k.numerator.evaluate((x) => {
      const t = k.symbols.get(x);
      return t === undefined ? undefined : ev.term(t);
    });
    if (det?.isZero()) for (const v of k.unknowns) free.add(v);
  }
  if (free.size === 0) return free;
  const forward = new Set(c.forward);
  const definers = [
    ...c.bindings.map((b) => ({ defines: [b.unknown], reads: [...equationReads(system, b.equation)] })),
    ...c.blocks.map((k) => ({
      defines: k.unknowns,
      reads: k.equations.flatMap((e) => [...equationReads(system, e)]).filter((v) => !k.scope.includes(v)),
    })),
    ...system.divisions
      .filter((k) => forward.has(k.at))
      .map((k) => ({ defines: [k.quotient, k.remainder], reads: [...readsVariables(system, k.dividend)] })),
  ];
  for (let grew = true; grew; ) {
    grew = false;
    for (const x of definers) {
      if (x.defines.every((v) => free.has(v)) || !x.reads.some((v) => free.has(v) && !x.defines.includes(v))) continue;
      for (const v of x.defines) free.add(v);
      grew = true;
    }
  }
  return free;
}

/**
 * The quotients of a case, by path, whose divisor is solved for and that must take the value 0 here, with the
 * numerator known here too: over a numerator read at the call, `0 / h` may be 0 for every `h`, and the call decides.
 */
function vacuousIn(c: DeterminedCase, ev: Evaluator): Path[] {
  const out: Path[] = [];
  const times = new BindingTimes(c.opened);
  for (const b of c.bindings) {
    if (b.source.kind !== "term") continue;
    const source = b.source.term;
    b.way.steps.forEach((step, k) => {
      if (step.node.op !== "$ratio" || step.index !== 1 || step.time === "call") return;
      if (times.term(step.node.args[0] as Term) === "call") return;
      const top = ev.term(source);
      const v = top === undefined ? undefined : valuesDown(b.way, top, (t) => ev.term(t))[k];
      if (v?.isZero()) out.push(step.node.at);
    });
  }
  return out.sort(compareText);
}

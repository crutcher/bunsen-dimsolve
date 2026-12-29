/**
 * Strategies (spec/stages.md, The caller's operations; rule 5): the target config a compile takes, and the strategy
 * sections a `ProcessTemplate` (template.ts) and a `ProcessInstance` (instantiate.ts) keep.
 *
 * A {@link TargetConfig} lists the strategies a compile may use, in order of preference, each with its restrictions,
 * and `select`: `first` keeps the section of the first strategy sufficient for the contract, `all` one from each.
 * The strategies' names and restrictions are this implementation's own, so a target config is written for it alone.
 * This implementation has three, each sufficient for every contract whose determination is `solvable`, and none for
 * another: none of them has a restriction yet, so a contract is beyond profile only by its determination.
 *
 * - **`reference`** keeps an empty section: its plan is the reference determination, which invoke runs, each block
 *   by elimination at the call (invoke.ts). It gives the reference report.
 * - **`factored`** plans, at compile, which blocks to factor: each whose every coefficient reads only constants and
 *   parameters, as written ({@link factorable}). Its instance section holds each such block's inverse, computed once
 *   at instantiate ({@link instantiateSections}); each call computes the block's rests and multiplies. Other blocks,
 *   and a block whose coefficients have no value at instantiate, are eliminated at the call. Taint is tracked as the
 *   reference tracks it, so its reports are the reference's too.
 * - **`fast-reject`** runs the factored plan, and stops each case at the first check that fails, its guards among
 *   them: that case doesn't hold. A call is accepted when exactly one case holds, and otherwise rejected with no
 *   failures: a bare rejection. Its runs never consult taint: every taint starts at a failure, so a case fails
 *   exactly when some check fails (spec/stages.md, invoke). This implementation guarantees `diagnostics`, so
 *   `invoke` (invoke.ts) runs each bare rejection again through the reference strategy, which gives its report.
 *
 * Every strategy runs every case of the instance (spec/levels.md, L4). A block bound before a split is in each case
 * below it, and is planned and factored once.
 *
 * Every strategy gives the same outcome for each instance and each call, the same witness and the same shapes
 * (strategy.test.ts). Instantiate's checks are shared: a section is made only for an instance that is instantiated.
 *
 * @module
 */
import { blockLinear, type LinearOps, timeOps } from "./affine.js";
import type { Block, Determination, DeterminedCase } from "./determine.js";
import { inverse } from "./elimination.js";
import { BindingTimes, type Env, Evaluator } from "./evaluate.js";
import { Rat } from "./rational.js";
import type { System } from "./system.js";

/** The names of this implementation's strategies. */
export const STRATEGY_NAMES = ["reference", "factored", "fast-reject"] as const;

/** A strategy's name. */
export type StrategyName = (typeof STRATEGY_NAMES)[number];

/** Whether a word names one of this implementation's strategies. */
export function isStrategyName(word: string): word is StrategyName {
  return (STRATEGY_NAMES as readonly string[]).includes(word);
}

/** A strategy's restrictions when it has none to state: an empty object. */
export type NoRestrictions = Readonly<Record<string, never>>;

/** A strategy a target config permits, by name, with its restrictions. */
export type Strategy =
  | {
      /** The reference strategy: the reference determination, each block eliminated at the call. */
      readonly name: "reference";
      /** None. */
      readonly restrictions: NoRestrictions;
    }
  | {
      /** Blocks whose coefficients read only constants and parameters factored once, at instantiate. */
      readonly name: "factored";
      /** None. */
      readonly restrictions: NoRestrictions;
    }
  | {
      /** The factored plan, stopping at the first failing check with a bare rejection. */
      readonly name: "fast-reject";
      /** None. */
      readonly restrictions: NoRestrictions;
    };

/** Which sections a compile keeps: the first sufficient strategy's, or every sufficient strategy's. */
export type Select = "first" | "all";

/** A compile's target config (spec/stages.md, The caller's operations). */
export interface TargetConfig {
  /** The strategies a compile may use, in order of preference: at least one, each name once. */
  readonly strategies: readonly [Strategy, ...Strategy[]];
  /** Which sections to keep. */
  readonly select: Select;
}

/**
 * A strategy by its name, with no restrictions.
 *
 * @example
 * ```ts
 * strategy("factored"); // { name: "factored", restrictions: {} }
 * ```
 */
export function strategy(name: StrategyName): Strategy {
  return { name, restrictions: {} };
}

/** The default target config: the reference strategy alone. */
export const DEFAULT_TARGET: TargetConfig = { strategies: [strategy("reference")], select: "first" };

/**
 * A target config from the strategies' names, in order, and `select`, or why there is none: a list that is empty,
 * that names a strategy this implementation doesn't have, or that names one twice.
 *
 * @example
 * ```ts
 * targetConfig(["factored", "reference"], "all"); // { strategies: [{ name: "factored", … }, …], select: "all" }
 * targetConfig(["fast"], "first"); // "'fast' is not a strategy: reference, factored, fast-reject"
 * ```
 */
export function targetConfig(names: readonly string[], select: Select): TargetConfig | string {
  const strategies: Strategy[] = [];
  for (const n of names) {
    if (!isStrategyName(n)) return `'${n}' is not a strategy: ${STRATEGY_NAMES.join(", ")}`;
    if (strategies.some((s) => s.name === n)) return `'${n}' is listed twice`;
    strategies.push(strategy(n));
  }
  const [first, ...rest] = strategies;
  if (first === undefined) return "a target config lists at least one strategy";
  return { strategies: [first, ...rest], select };
}

/**
 * A target config's text, as the command line writes it: the names joined by `,`, then `select`.
 *
 * @example
 * ```ts
 * targetLabel(DEFAULT_TARGET); // "reference (select first)"
 * ```
 */
export function targetLabel(t: TargetConfig): string {
  return `${t.strategies.map((s) => s.name).join(",")} (select ${t.select})`;
}

/** The factored plan of a template: the blocks factored at instantiate. */
export interface FactoredPlan {
  /** The blocks whose every coefficient reads only constants and parameters, in the determination's order. */
  readonly blocks: readonly Block[];
}

/** A template's strategy section: a strategy's plan, by its name. */
export type TemplateSection =
  | {
      /** The reference strategy: its plan is the reference determination, in the template's shared part. */
      readonly strategy: "reference";
    }
  | {
      /** The factored strategy. */
      readonly strategy: "factored";
      /** Its plan. */
      readonly plan: FactoredPlan;
    }
  | {
      /** The fast-reject strategy. */
      readonly strategy: "fast-reject";
      /** Its plan: the factored one. */
      readonly plan: FactoredPlan;
    };

/** A block factored at instantiate: the inverse of its coefficients, on the instance's values. */
export interface Factor {
  /**
   * The inverse of its coefficient matrix, rows and columns in the block's order: rows by its unknowns, columns by
   * its equations.
   */
  readonly inverse: readonly (readonly Rat[])[];
}

/** The factored plan of an instance: each block factored on its values. */
export interface FactoredInstancePlan {
  /** Each block factored at instantiate, with its factor. A block not here is eliminated at the call. */
  readonly factors: ReadonlyMap<Block, Factor>;
}

/** An instance's strategy section: a strategy's plan on the instance's values, by its name. */
export type InstanceSection =
  | {
      /** The reference strategy: nothing is planned at instantiate. */
      readonly strategy: "reference";
    }
  | {
      /** The factored strategy. */
      readonly strategy: "factored";
      /** Its plan. */
      readonly plan: FactoredInstancePlan;
    }
  | {
      /** The fast-reject strategy. */
      readonly strategy: "fast-reject";
      /** Its plan: the factored one. */
      readonly plan: FactoredInstancePlan;
    };

/** The reference strategy's instance section, which any instance can run: it plans nothing. */
export const REFERENCE_SECTION: InstanceSection = { strategy: "reference" };

/**
 * Whether a block can be factored at instantiate: every coefficient of its equations, in its scope, reads only
 * constants and parameters, as written, through syms ({@link timeOps}). A coefficient that cancels to a parameter's
 * value, such as `[$add, k, [$sub, n, n]]` with `n` a bound variable, still reads `n`, whose taint its variables carry, so its
 * block is eliminated at the call.
 *
 * @example
 * ```ts
 * // a: [[$add, h, [$mul, k, w]], [$sub, h, w]], k a parameter: factorable. a: [[$add, h, [$mul, n, w]], [$sub, h, w]], n a variable: not.
 * factorable(system, block); // true
 * ```
 */
export function factorable(system: Pick<System, "syms">, block: Block): boolean {
  const rows = blockLinear(system, block, timeOps(system), () => "call");
  return rows?.every((r) => [...r.coefs.values()].every((t) => t !== "call")) === true;
}

/**
 * The strategy sections a compile keeps: none when the determination is not `solvable`; otherwise, of the
 * strategies the target lists, each once, in order, those sufficient for the contract, the first alone under
 * `select: first`. Every strategy here is sufficient for every solvable contract. A block is planned over the
 * determination's opened system.
 *
 * @example
 * ```ts
 * planSections(determination, DEFAULT_TARGET); // [{ strategy: "reference" }]
 * ```
 */
export function planSections(determination: Determination, target: TargetConfig): TemplateSection[] {
  if (determination.outcome !== "solvable") return [];
  // A block bound before a split is in every case below it: it is planned once, over the first case that holds it.
  const plan = (): FactoredPlan => {
    const blocks: Block[] = [];
    for (const c of determination.reference.cases) {
      for (const k of c.blocks) if (!blocks.includes(k) && factorable(c.opened, k)) blocks.push(k);
    }
    return { blocks };
  };
  const sections: TemplateSection[] = [];
  const seen = new Set<StrategyName>();
  for (const s of target.strategies) {
    if (seen.has(s.name)) continue;
    seen.add(s.name);
    sections.push(s.name === "reference" ? { strategy: "reference" } : { strategy: s.name, plan: plan() });
    if (target.select === "first") break;
  }
  return sections;
}

/**
 * Factors a block on an instance's values: the inverse of its coefficients, evaluated by `ev` over the parameter
 * values; `undefined` when a coefficient has no value here, such as one whose divisor is 0 under a requirement
 * guarded at the call, or when the block is singular. Either way the block is eliminated at the call, which reports
 * what fails there.
 *
 * @example
 * ```ts
 * // a: [[$add, h, [$mul, k, w]], [$sub, h, w]], k = 2: [[1, 2], [1, −1]]⁻¹.
 * factor(system, block, ev)?.inverse.map((r) => r.map(String)); // [["1/3", "2/3"], ["1/3", "-1/3"]]
 * ```
 */
export function factor(system: Pick<System, "syms">, block: Block, ev: Evaluator): Factor | undefined {
  // Values known here, and `null` for those known only at the call: an accepted dim, or a term over a variable.
  // A factorable block's coefficients read none of the latter.
  const times = new BindingTimes(system);
  const ops: LinearOps<Rat | null> = {
    constant: (r) => r,
    leaf: (t) => (times.term(t) === "call" ? null : ev.term(t)),
    add: (a, b) => (a === null || b === null ? null : a.add(b)),
    neg: (a) => (a === null ? null : a.neg()),
    mul: (a, b) => (a === null || b === null ? null : a.mul(b)),
    invert: (d) => (d === null ? null : Rat.ONE.div(d)),
  };
  const rows = blockLinear(system, block, ops, () => null);
  if (rows === undefined) return undefined;
  const matrix: Rat[][] = [];
  for (const r of rows) {
    const row: Rat[] = [];
    for (const v of block.unknowns) {
      const c = r.coefs.get(v);
      if (c === null) return undefined;
      row.push(c ?? Rat.ZERO);
    }
    matrix.push(row);
  }
  const inv = inverse(matrix);
  return inv === undefined ? undefined : { inverse: inv };
}

/**
 * The sections of an instantiated instance, one for each of its template's sections, in order. `cases` are the
 * instance's cases (instantiate.ts): a block of a case it dropped is not factored. `env` gives the instance's
 * parameter values, over which each block's coefficients are evaluated, in the system of a case that holds it.
 *
 * @example
 * ```ts
 * instantiateSections(instance.cases, template.sections, env); // [{ strategy: "factored", plan: { factors: … } }]
 * ```
 */
export function instantiateSections(
  cases: readonly DeterminedCase[],
  sections: readonly TemplateSection[],
  env: Env,
): InstanceSection[] {
  // Each block's system, that of the first case that holds it, and an evaluator over it.
  const over = new Map<Block, { system: Pick<System, "syms">; ev: Evaluator }>();
  for (const c of cases) {
    const ev = new Evaluator(c.opened, env);
    for (const k of c.blocks) if (!over.has(k)) over.set(k, { system: c.opened, ev });
  }
  // A block is factored once, whichever sections plan it.
  const known = new Map<Block, Factor | undefined>();
  const factorOf = (k: Block) => {
    const o = over.get(k);
    if (o === undefined) return undefined;
    if (!known.has(k)) known.set(k, factor(o.system, k, o.ev));
    return known.get(k);
  };
  return sections.map((s) => {
    if (s.strategy === "reference") return { strategy: "reference" };
    const factors = new Map<Block, Factor>();
    for (const k of s.plan.blocks) {
      const f = factorOf(k);
      if (f !== undefined) factors.set(k, f);
    }
    return { strategy: s.strategy, plan: { factors } };
  });
}

/**
 * Stage 7, invoke (spec/stages.md): a {@link ProcessInstance} and the accepted shapes' values to a
 * {@link ProcessSolution}, or a rejection with the reference report.
 *
 * Invoke runs the reference determination: each variable from its defining equation, each sym from its definition, each
 * yielded dim from its expression, and every other equation as a check. Each value is **clean** or **tainted**: tainted
 * when it fails its own membership, when an operand of its operator fails a requirement, when it is past the bound, or
 * when it reads a tainted value. A rejection reports every failure on the boundary, the failures that read only clean
 * values, and no other. That set doesn't depend on the order of evaluation, so this implementation guarantees
 * `diagnostics`: its reports are the reference's.
 *
 * @module
 */
import { apply, holds, OPERAND_REQUIREMENTS } from "./evaluate.js";
import type { ProcessInstance } from "./instantiate.js";
import { Membership } from "./membership.js";
import { compareText, type Path } from "./path.js";
import type { Rat } from "./rational.js";
import type { Rel, Term } from "./system.js";

/** A check that failed at a call (spec/format.md, An invocation's outcome). */
export interface Failure {
  /**
   * What failed. L0 gives `membership`, `equality` and `bound`, a value past the bound, with no value; `rule` is a
   * comparison rule's, from L4.
   */
  readonly check: "membership" | "equality" | "rule" | "bound";
  /** The path of the constraint that failed. */
  readonly at: Path;
  /** The value that failed it, if the check has one. */
  readonly value: Rat | undefined;
}

/** What an accepted invocation gives: the witness, and every shape, evaluated. */
export interface ProcessSolution {
  /** Each determined variable's value, in the order written. */
  readonly witness: ReadonlyMap<string, Rat>;
  /** Every shape's dims: the accepted shapes as given, then the yielded ones, in the order written. */
  readonly shapes: ReadonlyMap<string, readonly Rat[]>;
}

/** An invocation's outcome. */
export type InvocationOutcome =
  | { readonly outcome: "accepted"; readonly solution: ProcessSolution }
  | { readonly outcome: "rejected"; readonly failures: readonly Failure[] };

/** A value, with whether it is tainted. A term with no value is always tainted. */
interface Val {
  readonly value: Rat | undefined;
  readonly tainted: boolean;
}

const TAINTED: Val = { value: undefined, tainted: true };

/** Orders failures as a result does: by `at`, then `check`, then `value`, with no value first. */
function compareFailures(a: Failure, b: Failure): number {
  const byValue = (x: Rat | undefined, y: Rat | undefined) =>
    x === undefined ? (y === undefined ? 0 : -1) : y === undefined ? 1 : x.compare(y);
  return compareText(a.at, b.at) || compareText(a.check, b.check) || byValue(a.value, b.value);
}

class Run {
  readonly failures: Failure[] = [];
  private readonly terms = new Map<Path, Val>();
  private readonly vars = new Map<string, Val>();
  private readonly syms = new Map<string, Val>();
  private readonly givens = new Map<Path, Val>();
  private readonly instance: ProcessInstance;
  private readonly shapes: ReadonlyMap<string, readonly Rat[]>;

  constructor(instance: ProcessInstance, shapes: ReadonlyMap<string, readonly Rat[]>) {
    this.instance = instance;
    this.shapes = shapes;
  }

  private get system() {
    return this.instance.template.system;
  }

  fail(check: Failure["check"], at: Path, value: Rat | undefined): void {
    this.failures.push({ check, at, value });
  }

  /** Checks a clean value against a membership; a failure is reported, and taints the value. */
  member(v: Val, m: Membership, at: Path): Val {
    if (v.tainted || v.value === undefined || m.contains(v.value)) return v;
    this.fail("membership", at, v.value);
    return { value: v.value, tainted: true };
  }

  /** A given dim of an accepted shape: an input, checked against the implicit membership of dims. */
  given(shape: string, index: number, at: Path): Val {
    const known = this.givens.get(at);
    if (known !== undefined) return known;
    const value = this.shapes.get(shape)?.[index];
    const v = value === undefined ? TAINTED : this.member({ value, tainted: false }, Membership.INT_GE_1, at);
    this.givens.set(at, v);
    return v;
  }

  variable(name: string): Val {
    const known = this.vars.get(name);
    if (known !== undefined) return known;
    const d = this.instance.template.determination;
    const binding = d.outcome === "solvable" ? d.reference.bindings.find((b) => b.variable === name) : undefined;
    const decl = this.system.variables.find((v) => v.name === name);
    let v: Val = TAINTED;
    if (binding?.kind === "dim") v = this.given(binding.shape, binding.index, binding.at);
    if (binding?.kind === "rule") {
      const rule = this.system.rules.find((r) => r.name === binding.rule);
      if (rule !== undefined) v = this.term(binding.side === "lhs" ? rule.rel.rhs : rule.rel.lhs);
    }
    if (decl !== undefined) v = this.member(v, decl.membership, decl.at);
    this.vars.set(name, v);
    return v;
  }

  sym(name: string): Val {
    const known = this.syms.get(name);
    if (known !== undefined) return known;
    const decl = this.system.syms.find((s) => s.name === name);
    let v = decl === undefined ? TAINTED : this.term(decl.def);
    if (decl?.membership !== undefined) v = this.member(v, decl.membership, decl.at);
    this.syms.set(name, v);
    return v;
  }

  term(t: Term): Val {
    const known = this.terms.get(t.at);
    if (known !== undefined) return known;
    const v = this.compute(t);
    this.terms.set(t.at, v);
    return v;
  }

  private compute(t: Term): Val {
    switch (t.kind) {
      case "const":
        return { value: t.value, tainted: false };
      case "param": {
        const value = this.instance.params.get(t.name);
        return value === undefined ? TAINTED : { value, tainted: false };
      }
      case "var":
        return this.variable(t.name);
      case "sym":
        return this.sym(t.name);
      case "op": {
        const args = t.args.map((a) => this.term(a));
        const values = args.map((a) => a.value);
        const tainted = args.some((a) => a.tainted);
        if (values.some((v) => v === undefined)) return TAINTED;
        const vs = values as Rat[];
        const applied = apply(t.op, vs);
        if (applied.kind === "operand") {
          // A failed requirement taints the operator's value, not the operand's; it is on the boundary when the
          // values it reads, the operand and any value that decides whether it applies, are clean.
          const failed = applied.index;
          const reads = OPERAND_REQUIREMENTS[t.op].some((r) => r.index === failed && r.whenExponentNegative)
            ? [args[failed], args[1]]
            : [args[failed]];
          if (reads.every((a) => a !== undefined && !a.tainted))
            this.fail("membership", t.args[failed]?.at ?? t.at, vs[failed]);
          return TAINTED;
        }
        if (applied.kind === "bound") {
          // A value past the bound is no value: on the boundary when the operands it is computed from are clean.
          if (!tainted) this.fail("bound", t.at, undefined);
          return TAINTED;
        }
        return { value: applied.value, tainted };
      }
      case "if": {
        const c = this.rel(t.cond);
        if (c.holds === undefined) return TAINTED;
        const branch = this.term(c.holds ? t.then : t.else);
        return { value: branch.value, tainted: branch.tainted || c.tainted };
      }
    }
  }

  rel(r: Rel): { holds: boolean | undefined; tainted: boolean; rhs: Val } {
    const a = this.term(r.lhs);
    const b = this.term(r.rhs);
    const tainted = a.tainted || b.tainted;
    if (a.value === undefined || b.value === undefined) return { holds: undefined, tainted: true, rhs: b };
    return { holds: holds(r.rel, a.value, b.value), tainted, rhs: b };
  }

  /** Runs every assignment and check of the reference determination. */
  all(): void {
    const s = this.system;
    const d = this.instance.template.determination;
    if (d.outcome !== "solvable") return;
    const defining = new Set(d.reference.bindings.map((b) => b.at));
    for (const v of s.variables) this.variable(v.name);
    for (const sym of s.syms) this.sym(sym.name);
    for (const shape of s.accepts) {
      shape.dims.forEach((dim, i) => {
        const g = this.given(shape.name, i, dim.at);
        if (defining.has(dim.at)) return;
        const e = this.term(dim);
        if (e.value !== undefined && g.value !== undefined && !e.tainted && !g.tainted && !e.value.equals(g.value)) {
          this.fail("equality", dim.at, e.value);
        }
      });
    }
    for (const shape of s.yields)
      for (const dim of shape.dims) this.member(this.term(dim), Membership.INT_GE_1, dim.at);
    const signatureRules = new Set(this.instance.template.signature.rules);
    for (const rule of s.rules) {
      if (defining.has(rule.at) || signatureRules.has(rule.name)) continue;
      const r = this.rel(rule.rel);
      if (r.holds !== false || r.tainted) continue;
      if (rule.rel.rel === "=") this.fail("equality", rule.at, r.rhs.value);
      else this.fail("rule", rule.at, undefined);
    }
    const signatureRequires = new Set(this.instance.template.signature.requires);
    for (const q of s.requires) {
      if (signatureRequires.has(q.name)) continue;
      let tainted = false;
      let applies = true;
      for (const w of q.when) {
        const r = this.rel(w);
        tainted ||= r.tainted;
        if (r.holds !== true) {
          applies = false;
          break;
        }
      }
      if (!applies) continue;
      const v = this.term(q.term);
      if (!tainted && !v.tainted && v.value !== undefined && !q.membership.contains(v.value)) {
        this.fail("membership", q.at, v.value);
      }
    }
  }

  solution(): ProcessSolution {
    const s = this.system;
    const witness = new Map<string, Rat>();
    for (const v of s.variables) {
      const value = this.variable(v.name).value;
      if (!v.latent && value !== undefined) witness.set(v.name, value);
    }
    const shapes = new Map<string, readonly Rat[]>();
    for (const shape of s.accepts) shapes.set(shape.name, this.shapes.get(shape.name) ?? []);
    for (const shape of s.yields) {
      shapes.set(
        shape.name,
        shape.dims.map((d) => this.term(d).value).filter((v): v is Rat => v !== undefined),
      );
    }
    return { witness, shapes };
  }
}

/**
 * Invokes an instance on the accepted shapes' values. The instance's template must be `solvable`.
 *
 * @example
 * ```ts
 * invoke(instance, new Map([["x", [Rat.of(2n), Rat.of(3n), Rat.of(6n)]]]));
 * // { outcome: "rejected", failures: [{ check: "equality", at: "contract.accepts.x[1]", value: 2 }] }
 * ```
 */
export function invoke(instance: ProcessInstance, shapes: ReadonlyMap<string, readonly Rat[]>): InvocationOutcome {
  const run = new Run(instance, shapes);
  run.all();
  if (run.failures.length === 0) return { outcome: "accepted", solution: run.solution() };
  const sorted = [...run.failures].sort(compareFailures);
  const failures = sorted.filter((f, i) => i === 0 || compareFailures(f, sorted[i - 1] as Failure) !== 0);
  return { outcome: "rejected", failures };
}

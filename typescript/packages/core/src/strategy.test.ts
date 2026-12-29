import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { instantiate, type ProcessInstance } from "./instantiate.js";
import { type BlockTrace, invoke, invokeSection, isBare, reportByReference, type SectionOutcome } from "./invoke.js";
import type { Profile } from "./profile.js";
import { Rat } from "./rational.js";
import { readCase } from "./read.js";
import { type ResolvedCase, resolveCase } from "./resolve.js";
import {
  DEFAULT_TARGET,
  factorable,
  type InstanceSection,
  planSections,
  REFERENCE_SECTION,
  strategy,
  type TargetConfig,
  targetConfig,
  targetLabel,
} from "./strategy.js";
import { compile } from "./template.js";
import {
  arbL1CaseText,
  arbL2CaseText,
  arbL3CaseText,
  arbL4CaseText,
  arbL5CaseText,
  withEdgeDims,
  withSingularBlocks,
} from "./testing/arbitraries.js";
import { onlyCase, resolvedCase } from "./testing/cases.js";
import { noCounts, strategiesAgree, TARGETS } from "./testing/strategies.js";

const L2: Profile = { level: "L2", extensions: [] };
const L5: Profile = { level: "L5", extensions: [] };
const ALL: TargetConfig = {
  strategies: [strategy("reference"), strategy("factored"), strategy("fast-reject")],
  select: "all",
};
const BIG = 9007199254740991n;

/** A block over a parameter `k`, `[$ratio, [$add, h, [$mul, k, w]], 2]` and `[$sub, h, w]`, with a surplus dim `[$add, h, w]`, a check. */
const FACTORED = `
contract:
  params: {k: {domain: rat}}
  for_some: {h: {domain: rat}, w: {domain: rat}}
  accepts: {a: [[$ratio, [$add, h, [$mul, k, w]], 2], [$sub, h, w], [$add, h, w]]}
instances: {i: {k: 1}}
`;

function instanceOf(text: string, k: bigint, target: TargetConfig = ALL): ProcessInstance {
  const o = instantiate(compile(resolvedCase(text), L2, target), new Map([["k", Rat.of(k)]]));
  if (o.outcome !== "instantiated") throw new Error(o.outcome);
  return o.instance;
}

function section(inst: ProcessInstance, name: InstanceSection["strategy"]): InstanceSection {
  const s = inst.sections.find((x) => x.strategy === name);
  if (s === undefined) throw new Error(`no ${name} section`);
  return s;
}

function shapesOf(a: bigint[]): Map<string, Rat[]> {
  return new Map([["a", a.map((x) => Rat.of(x))]]);
}

function show(o: SectionOutcome): string[] {
  if (o.outcome === "accepted") return [...o.solution.witness].map(([k, v]) => `${k}=${v}`);
  if (o.failures === undefined) return ["bare"];
  return o.failures.map((f) => `${f.check} ${f.at}${f.value === undefined ? "" : ` ${f.value}`}`);
}

/** Runs a section with a trace, and gives its outcome and its blocks' traces. */
function traced(inst: ProcessInstance, s: InstanceSection, a: bigint[]): { out: string[]; blocks: BlockTrace[] } {
  const blocks: BlockTrace[] = [];
  const out = show(invokeSection(inst, s, shapesOf(a), (t) => blocks.push(t)));
  return { out, blocks };
}

describe("target configs", () => {
  it("are an ordered list of at least one strategy, each once, and a select", () => {
    expect(targetConfig(["factored", "reference"], "all")).toEqual({
      strategies: [strategy("factored"), strategy("reference")],
      select: "all",
    });
    expect(targetConfig([], "first")).toMatch(/at least one/);
    expect(targetConfig(["factored", "factored"], "first")).toMatch(/twice/);
    expect(targetConfig(["fast"], "first")).toMatch(/not a strategy/);
    expect(targetLabel(DEFAULT_TARGET)).toBe("reference (select first)");
  });

  it("keep the first sufficient strategy's section, or every one's, and none for a contract not solvable", () => {
    const r = resolvedCase(FACTORED);
    const t = compile(r, L2);
    expect(t.target).toBe(DEFAULT_TARGET);
    expect(t.sections).toEqual([{ strategy: "reference" }]);
    const first = compile(r, L2, { strategies: [strategy("fast-reject"), strategy("reference")], select: "first" });
    expect(first.sections.map((s) => s.strategy)).toEqual(["fast-reject"]);
    expect(compile(r, L2, ALL).sections.map((s) => s.strategy)).toEqual(["reference", "factored", "fast-reject"]);
    const undetermined = resolvedCase(
      "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w]]}}",
    );
    const u = compile(undetermined, L2, ALL);
    expect(u.determination.outcome).toBe("undetermined");
    expect(planSections(u.determination, ALL)).toEqual([]);
  });
});

describe("factorable", () => {
  function blocks(text: string): boolean[] {
    const d = compile(resolvedCase(text), L2).determination;
    if (d.outcome !== "solvable") throw new Error(d.outcome);
    return onlyCase(d.reference).blocks.map((k) => factorable(onlyCase(d.reference).opened, k));
  }

  it("is a block whose every coefficient reads only constants and parameters, as written", () => {
    expect(blocks(FACTORED)).toEqual([true]);
    expect(
      blocks("contract: {for_some: {h: {domain: rat}, w: {domain: rat}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}"),
    ).toEqual([true]);
    // A coefficient that reads a bound variable, even one that cancels to a parameter's value: eliminated at the call.
    const read = (c: string) =>
      `contract: {params: {k: {domain: int}}, for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}}, accepts: {a: [n, [$add, h, [$mul, ${c}, w]], [$sub, h, w]]}}\ninstances: {i: {k: 1}}`;
    expect(blocks(read("n"))).toEqual([false]);
    expect(blocks(read("[$add, k, [$sub, n, n]]"))).toEqual([false]);
    // A rest that reads a bound variable doesn't matter.
    expect(blocks(read("k").replace("[$sub, h, w]", "[$sub, h, [$add, w, n]]"))).toEqual([true]);
  });
});

describe("the factored strategy", () => {
  it("factors a block over a parameter at instantiate, and substitutes at each call", () => {
    const inst = instanceOf(FACTORED, 1n);
    const f = section(inst, "factored");
    expect(f.strategy === "factored" && [...f.plan.factors.values()].map((x) => x.inverse.map((r) => r.map(String))))
      // Each row is its given value less its expression: [[−1/2, −1/2], [−1, 1]]⁻¹.
      .toEqual([
        [
          ["-1", "-1/2"],
          ["-1", "1/2"],
        ],
      ]);
    const { out, blocks } = traced(inst, f, [6n, 3n, 12n]);
    expect(out).toEqual(["h=15/2", "w=9/2"]);
    expect(blocks.map((b) => [b.factored, b.result, b.tainted])).toEqual([[true, "solved", false]]);
    expect(show(invokeSection(inst, REFERENCE_SECTION, shapesOf([6n, 3n, 12n])))).toEqual(out);
    expect(traced(inst, REFERENCE_SECTION, [6n, 3n, 12n]).blocks.map((b) => b.factored)).toEqual([false]);
  });

  it("finds an instance whose block is singular at instantiate unsolvable, as every strategy does", () => {
    for (const target of TARGETS) {
      const o = instantiate(compile(resolvedCase(FACTORED), L2, target), new Map([["k", Rat.of(-1n)]]));
      expect(o).toEqual({ outcome: "unsolvable", free: ["h", "w"] });
    }
  });

  it("taints a block whose rest reads a tainted value, and reports what the reference reports", () => {
    const inst = instanceOf(FACTORED, 1n);
    const { out, blocks } = traced(inst, section(inst, "factored"), [0n, 3n, 9n]);
    expect(out).toEqual(["membership accepts.a[0] 0"]);
    expect(blocks.map((b) => [b.factored, b.result, b.tainted])).toEqual([[true, "solved", true]]);
    expect(show(invokeSection(inst, REFERENCE_SECTION, shapesOf([0n, 3n, 9n])))).toEqual(out);
  });

  it("fails a value past the bound at its variable, as the reference does", () => {
    const inst = instanceOf(FACTORED, 1n);
    const { out, blocks } = traced(inst, section(inst, "factored"), [BIG, 1n, 1n]);
    expect(out).toEqual(["bound for_some.h", "bound for_some.w"]);
    expect(blocks.map((b) => [b.factored, b.result])).toEqual([[true, "bound"]]);
    expect(show(invokeSection(inst, REFERENCE_SECTION, shapesOf([BIG, 1n, 1n])))).toEqual(out);
  });

  it("eliminates at the call a block whose coefficient reads a bound variable", () => {
    const text = `contract: {params: {k: {domain: int}}, for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}}, accepts: {a: [n, [$add, h, [$mul, [$add, k, [$sub, n, n]], w]], [$sub, h, w]]}}\ninstances: {i: {k: 1}}`;
    const inst = instanceOf(text, 2n);
    const { out, blocks } = traced(inst, section(inst, "factored"), [0n, 6n, 3n]);
    expect(blocks.map((b) => [b.factored, b.tainted])).toEqual([[false, true]]);
    expect(out).toEqual(show(invokeSection(inst, REFERENCE_SECTION, shapesOf([0n, 6n, 3n]))));
  });
});

describe("the fast-reject strategy", () => {
  it("gives a bare rejection, whose rerun through the reference has the reference's failures", () => {
    const inst = instanceOf(FACTORED, 1n);
    const bad = shapesOf([6n, 3n, 10n]);
    const fast = invokeSection(inst, section(inst, "fast-reject"), bad);
    expect(isBare(fast)).toBe(true);
    expect(fast).toEqual({ outcome: "rejected", failures: undefined });
    const reference = ["equality accepts.a[2] 12"];
    expect(show(invokeSection(inst, REFERENCE_SECTION, bad))).toEqual(reference);
    expect(show(reportByReference(inst, bad))).toEqual(reference);
    // An instance whose first section is fast-reject: invoke reruns its bare rejection.
    const alone = instanceOf(FACTORED, 1n, { strategies: [strategy("fast-reject")], select: "first" });
    expect(alone.sections.map((s) => s.strategy)).toEqual(["fast-reject"]);
    expect(show(invoke(alone, bad))).toEqual(reference);
  });

  it("accepts with the reference's witness and shapes", () => {
    const inst = instanceOf(FACTORED, 1n);
    const good = shapesOf([6n, 3n, 12n]);
    expect(invokeSection(inst, section(inst, "fast-reject"), good)).toEqual(
      invokeSection(inst, REFERENCE_SECTION, good),
    );
  });
});

function tryResolve(text: string): ResolvedCase | undefined {
  const t = readCase(text);
  if (!t.ok) return undefined;
  const r = resolveCase(t.tree);
  return r.ok ? r.resolved : undefined;
}

describe("every strategy agrees", () => {
  it("on each instance's and each call's outcome, witness and shapes, and on reports, over generated contracts", async () => {
    const counts = noCounts();
    await fc.assert(
      fc.property(
        fc.oneof(
          { arbitrary: withEdgeDims(arbL2CaseText), weight: 2 },
          { arbitrary: withSingularBlocks(withEdgeDims(arbL2CaseText)), weight: 3 },
          withEdgeDims(arbL1CaseText),
          { arbitrary: withEdgeDims(arbL3CaseText), weight: 2 },
          { arbitrary: withSingularBlocks(withEdgeDims(arbL3CaseText)), weight: 2 },
          { arbitrary: withEdgeDims(arbL4CaseText), weight: 3 },
          { arbitrary: withEdgeDims(arbL5CaseText), weight: 3 },
        ),
        (text) => {
          const r = tryResolve(text);
          fc.pre(r !== undefined);
          expect(strategiesAgree(r, L5, counts)).toEqual([]);
        },
      ),
      { numRuns: 1500 },
    );
    // The interesting cases occur: factored blocks, tainted, past the bound, and with no value; blocks eliminated
    // under a factored plan; blocks singular at instantiate; acceptances and rejections, bare ones among them; and at
    // L3, blocks that hold a quotient, and divisions bound with their dividends; at L4, calls split into cases,
    // accepted by one, rejected where several hold, and with a cases failure; at L5, powers inverted, and values with
    // no exact root or log.
    const { factoredNoValue: _rare, ...required } = counts;
    for (const [k, v] of Object.entries(required)) expect(v, `${k}: ${JSON.stringify(counts)}`).toBeGreaterThan(0);
  }, 600000);
});

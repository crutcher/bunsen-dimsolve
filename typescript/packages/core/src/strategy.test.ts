import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { Evaluator } from "./evaluate.js";
import { instantiate, type ProcessInstance } from "./instantiate.js";
import { type BlockTrace, invoke, invokeSection, isBare, reportByReference, type SectionOutcome } from "./invoke.js";
import { Membership } from "./membership.js";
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
  arbLatentCaseText,
  arbTwoWaysCaseText,
  withEdgeDims,
  withSingularBlocks,
} from "./testing/arbitraries.js";
import { allPublic, firstValues, onlyCase, resolvedCase } from "./testing/cases.js";
import { noCounts, strategiesAgree, TARGETS } from "./testing/strategies.js";

const L2: Profile = { level: "L2", extensions: [] };
const L4: Profile = { level: "L4", extensions: [] };
const L5: Profile = { level: "L5", extensions: [] };
const L5_LATENT: Profile = { level: "L5", extensions: ["latent"] };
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
          { arbitrary: arbLatentCaseText.map((t) => `${t}# latent\n`), weight: 3 },
        ),
        (text) => {
          const r = tryResolve(text);
          fc.pre(r !== undefined);
          // A case that `latent` seals runs at L5 with it; every other at L5 alone, which it gives as before.
          expect(strategiesAgree(r, text.endsWith("# latent\n") ? L5_LATENT : L5, counts)).toEqual([]);
        },
      ),
      { numRuns: 1500 },
    );
    // The interesting cases occur: factored blocks, tainted, past the bound, and with no value; blocks eliminated
    // under a factored plan; blocks singular at instantiate; acceptances and rejections, bare ones among them; and at
    // L3, blocks that hold a quotient, and divisions bound with their dividends; at L4, calls split into cases,
    // accepted by one, rejected where several hold, and with a cases failure; at L5, powers inverted, and values with
    // no exact root or log; with `latent`, nodes sealed, and calls their existence conditions reject.
    const { factoredNoValue: _rare, ...required } = counts;
    for (const [k, v] of Object.entries(required)) expect(v, `${k}: ${JSON.stringify(counts)}`).toBeGreaterThan(0);
  }, 600000);
});

/** conformance/levels/l4/undecided_case/: at L4 `h` is inverted through the factor `c + 4`, and at L5 from the power. */
const UNDECIDED = `
contract:
  for_some: {c: {domain: int}, h: {domain: int, ge: 1}}
  accepts: {x: [[$abs, [$add, c, 2]], [$pow, h, c], [$sub, [$mul, h, [$add, c, 4]], [$mul, 3, c]]]}
invocations:
  two: {shapes: {x: [2, 1, 12]}}
  one: {shapes: {x: [3, 2, 7]}}
`;

/** Each section's outcome for a call, at a profile, under every strategy, by the strategy's name. */
function everySection(text: string, profile: Profile, x: bigint[]): string[] {
  const o = instantiate(compile(resolvedCase(text), profile, ALL), new Map());
  if (o.outcome !== "instantiated") throw new Error(o.outcome);
  const shapes = new Map([["x", x.map((v) => Rat.of(v))]]);
  return o.instance.sections.map((s) => `${s.strategy}: ${show(invokeSection(o.instance, s, shapes)).join(", ")}`);
}

describe("every solve that accepts agrees", () => {
  it("rejects where a case is undecided, under every strategy: fast-reject runs through a case it stopped", () => {
    for (const profile of [L4, L5]) {
      expect(everySection(UNDECIDED, profile, [2n, 1n, 12n])).toEqual([
        "reference: determinacy accepts.x[0]",
        "factored: determinacy accepts.x[0]",
        "fast-reject: bare",
      ]);
      expect(everySection(UNDECIDED, profile, [3n, 2n, 7n])).toEqual([
        "reference: c=1, h=2",
        "factored: c=1, h=2",
        "fast-reject: c=1, h=2",
      ]);
      expect(strategiesAgree(resolvedCase(UNDECIDED), profile, noCounts())).toEqual([]);
    }
  });

  it("whenever L4 and L5, or two strategies, accept one contract and one input, with the same witness", async () => {
    const seen = { calls: 0, both: 0, apart: 0, undecided: 0, chosen: 0 };
    /** A determination's bindings of each case, as text, to tell two levels' ways apart. */
    const ways = (inst: ProcessInstance) =>
      inst.cases.map((c) => c.bindings.map((b) => `${b.unknown}@${b.at}`).join(" ")).join(" | ");
    await fc.assert(
      fc.property(
        fc.oneof(
          {
            arbitrary: fc.record({
              text: arbTwoWaysCaseText,
              chosen: fc.option(fc.tuple(fc.integer({ min: -6, max: 6 }), fc.integer({ min: 0, max: 4 })), {
                freq: 4,
                nil: undefined,
              }),
              dims: fc.array(fc.integer({ min: 1, max: 20 }), { minLength: 3, maxLength: 3 }),
            }),
            weight: 4,
          },
          fc.record({
            text: fc.oneof(withEdgeDims(arbL4CaseText), withEdgeDims(arbL5CaseText)),
            chosen: fc.constant(undefined),
            dims: fc.constant([]),
          }),
        ),
        ({ text, chosen, dims }) => {
          const resolved = tryResolve(text);
          fc.pre(resolved !== undefined);
          const r = allPublic(resolved);
          const params = firstValues(r);
          // The calls: the case's own; or the shapes a witness chosen first gives, else the dims drawn.
          let witness: Map<string, Rat> | undefined;
          const calls: Map<string, Rat[]>[] = r.invocations.map(
            (inv) => new Map([...inv.shapes].map(([k, ds]) => [k, ds.map((d) => d.value)])),
          );
          if (r.invocations.length === 0) {
            const [c, h] = chosen ?? [0, 0];
            const w = new Map([
              ["c", Rat.of(BigInt(c))],
              ["h", Rat.of(BigInt(h))],
            ]);
            const ev = new Evaluator(r.system, { param: () => undefined, variable: (n) => w.get(n) });
            const given = r.system.accepts[0]?.dims.map((d) => ev.term(d)) ?? [];
            const ok =
              chosen !== undefined &&
              r.system.variables.every((v) => v.membership.contains(w.get(v.name) as Rat)) &&
              given.every((x) => x !== undefined && Membership.INT_GE_1.contains(x));
            if (ok) witness = w;
            calls.push(new Map([["x", ok ? (given as Rat[]) : dims.map((d) => Rat.of(BigInt(d)))]]));
          }
          const instances = [L4, L5].flatMap((profile) => {
            const t = compile(r, profile, ALL);
            if (t.determination.outcome !== "solvable") return [];
            const o = instantiate(t, params);
            return o.outcome === "instantiated" ? [{ profile, instance: o.instance }] : [];
          });
          for (const shapes of calls) {
            seen.calls++;
            const accepted: string[] = [];
            const byLevel = new Map<string, ProcessInstance>();
            for (const { profile, instance } of instances) {
              for (const s of instance.sections) {
                const o = invokeSection(instance, s, shapes);
                if (o.outcome === "rejected") {
                  if (o.failures?.some((f) => f.check === "determinacy")) seen.undecided++;
                  continue;
                }
                const w = r.system.variables.map((v) => `${v.name}=${o.solution.witness.get(v.name)}`).join(" ");
                accepted.push(`${profile.level} ${s.strategy}: ${w}`);
                byLevel.set(profile.level, instance);
                // A solve accepts only with the input's one solution: the chosen witness, when there is one.
                if (witness !== undefined) {
                  for (const v of r.system.variables) {
                    expect(o.solution.witness.get(v.name)?.toString()).toBe(witness.get(v.name)?.toString());
                  }
                  seen.chosen++;
                }
              }
            }
            const witnesses = new Set(accepted.map((a) => a.slice(a.indexOf(":"))));
            expect(witnesses.size, accepted.join("\n")).toBeLessThanOrEqual(1);
            const [l4, l5] = [byLevel.get("L4"), byLevel.get("L5")];
            if (l4 !== undefined && l5 !== undefined) {
              seen.both++;
              if (ways(l4) !== ways(l5)) seen.apart++;
            }
          }
        },
      ),
      { numRuns: 1500 },
    );
    // Both levels accept, by different ways, and a call is rejected where a case may hold another solution.
    for (const [k, v] of Object.entries(seen)) expect(v, `${k}: ${JSON.stringify(seen)}`).toBeGreaterThan(0);
  }, 600000);
});

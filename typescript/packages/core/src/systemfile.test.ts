import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { compareResults, compareStageData, yamlToData } from "./compare.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { runCase, runResolved, writeYaml } from "./result.js";
import { LoadError, type LoadedStage, loadSystem, resolveStageData, systemData } from "./systemfile.js";
import { arbCaseText, arbL3CaseText } from "./testing/arbitraries.js";
import { resolvedCase } from "./testing/cases.js";
import { isYamlFailure, readYaml } from "./yaml.js";

const FULL = { diagnostics: true, pruning: true, stages: true };
const L0 = { level: "L0", extensions: [] } as const;

function load(text: string): LoadedStage {
  const y = readYaml(text);
  if (isYamlFailure(y)) throw new Error(y.message);
  return loadSystem(y);
}

function loadError(text: string): string {
  try {
    load(text);
  } catch (e) {
    if (e instanceof LoadError) return e.at;
    throw e;
  }
  return "(loaded)";
}

/** spec/format.md, The system: the example case, and the system it resolves to. */
const EXAMPLE = `
contract:
  params: {tile: {domain: int_ge_1}}
  for_some: {h: {domain: int, ge: 1}}
  accepts: {x: [[$add, [$mul, h, tile], 2]]}
  yields: {y: [[$div, 64, tile]]}
instances:
  t32: {tile: 32}
`;

const EXAMPLE_SYSTEM = `
outcome: valid
system:
  params: {tile: {domain: int, ge: 1}}
  variables: {h: {domain: int, ge: 1}}
  accepts: {x: 1}
  syms: []
  terms:
    "accepts.x[0]": {apply: $add, args: [{term: "accepts.x[0].$add[0]"}, 2], time: call}
    "accepts.x[0].$add[0]": {apply: $mul, args: [h, tile], time: call}
    "yields.y[0]": {apply: $div, args: [64, tile], time: parameter}
  yields: {y: [{term: "yields.y[0]"}]}
  equations:
    - {at: "accepts.x[0]", left: {given: "$accept.x[0]"}, right: {term: "accepts.x[0]"}}
  divisions: []
  checks:
    - {at: "accepts.x[0]", of: {given: "$accept.x[0]"}, membership: {domain: int, ge: 1}}
    - {at: for_some.h, of: h, membership: {domain: int, ge: 1}}
  requirements:
    - {at: "yields.y[0]", of: {term: "yields.y[0]"}, membership: {domain: int, ge: 1}, time: parameter}
    - {at: "yields.y[0].$div[1]", of: tile, membership: {domain: rat, gt: 0}, time: parameter}
  instances:
    t32: {tile: 32}
`;

/** A case whose system has every kind of node: syms, an $if, a comparison rule, a declared requirement, divisions. */
const RICH = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int}}
  let:
    s: [$if, [$gt, k, 0], [$ratio, h, k]]
    m: {be: [$mod, h, 4], domain: int, ge: 0}
  rules:
    tall: [$ge, h, w]
    same: [$eq, w, [$div, h, 4]]
  requires: {q: {term: [$ceil, [$ratio, h, 2]], domain: int, when: [[$gt, [$mul, 2, k], 1]]}}
  accepts: {x: [h, w]}
  yields: {y: [s, m, [$floor, [$ratio, h, 4]]]}
instances: {k2: {k: 2}}
invocations: {i: {instance: k2, shapes: {x: [8, 2]}}}
`;

/** spec/format.md, The system: a guard of each kind, as conformance/stages/resolve/requirement_guards writes them. */
const GUARDS = `
contract:
  params: {t: {domain: rat}}
  for_some: {h: {domain: int}}
  requires: {q: {term: [$ratio, 1, h], domain: rat, when: [[$gt, [$mul, h, 2], 0]]}}
  accepts: {x: [h]}
  yields: {y: [[$if, [$gt, [$add, t, 1], 0], [$ratio, 6, t], 1], [$if, [$lt, [$add, t, 1], 0], 1, [$ratio, 6, t]], [$pow, h, [$sub, h, h]]]}
instances: {i: {t: 1}}
invocations: {three: {instance: i, shapes: {x: [3]}}}
`;

function printedSystem(text: string): string {
  return writeYaml(resolveStageData(resolveCase((readCase(text) as { ok: true; tree: never }).tree)));
}

describe("systemData", () => {
  it("prints the spec's example as the spec gives it", () => {
    const expected = readYaml(EXAMPLE_SYSTEM);
    if (isYamlFailure(expected)) throw new Error(expected.message);
    const actual = resolveStageData({ ok: true, resolved: resolvedCase(EXAMPLE) });
    expect(compareStageData(yamlToData(expected), actual, FULL)).toEqual([]);
  });

  it("names terms by path, gives each its time, and opens divisions whose dividend reads a variable", () => {
    const d = systemData(resolvedCase(RICH));
    expect(Object.keys(d.terms as object)).toEqual([
      "let.m.be",
      "let.s",
      "let.s.$if[1]",
      "requires.q.term",
      "requires.q.term.$ceil[0]",
      "requires.q.when[0].$gt[0]",
      "rules.same.$eq[1]",
      "yields.y[2]",
      "yields.y[2].$floor[0]",
    ]);
    expect((d.terms as Record<string, unknown>)["let.s"]).toEqual({
      apply: "$if",
      relation: ["$gt", "k", expect.anything()],
      args: [{ term: "let.s.$if[1]" }, expect.anything()],
      time: "call",
    });
    expect((d.terms as Record<string, unknown>)["rules.same.$eq[1]"]).toMatchObject({
      value: { quotient: "let.m.be" },
    });
    expect((d.divisions as { at: string }[]).map((x) => x.at)).toEqual(["let.m.be", "requires.q.term", "yields.y[2]"]);
    expect((d.syms as object[])[1]).toEqual({
      name: "m",
      be: { term: "let.m.be" },
      membership: { domain: "int", ge: expect.anything() },
      time: "call",
    });
  });

  it("lists checks and requirements by path, each guard a relation over operands", () => {
    const d = systemData(resolvedCase(RICH));
    expect((d.checks as { at: string }[]).map((c) => c.at)).toEqual([
      "accepts.x[0]",
      "accepts.x[1]",
      "for_some.h",
      "for_some.w",
      "requires.q",
      "rules.tall",
    ]);
    expect((d.checks as object[])[4]).toMatchObject({
      when: [["$gt", { term: "requires.q.when[0].$gt[0]" }, expect.anything()]],
    });
    expect(d.requirements).toEqual([
      { at: "let.m", of: "m", membership: { domain: "int", ge: expect.anything() }, time: "call" },
      {
        at: "let.s.$if[1].$ratio[1]",
        of: "k",
        membership: { domain: "rat", ne: expect.anything() },
        when: [["$gt", "k", expect.anything()]],
        time: "parameter",
      },
      { at: "yields.y[0]", of: "s", membership: { domain: "int", ge: expect.anything() }, time: "call" },
      { at: "yields.y[1]", of: "m", membership: { domain: "int", ge: expect.anything() }, time: "call" },
      {
        at: "yields.y[2]",
        of: { term: "yields.y[2]" },
        membership: { domain: "int", ge: expect.anything() },
        time: "call",
      },
    ]);
  });

  it("writes an $if's guard as its condition, negated for the else branch, and the base of $pow under [$lt, k, 0]", () => {
    const d = systemData(resolvedCase(GUARDS));
    const when = (at: string) => (d.requirements as { at: string; when?: unknown }[]).find((r) => r.at === at)?.when;
    const zero = expect.anything();
    expect(when("requires.q.term.$ratio[1]")).toEqual([["$gt", { term: "requires.q.when[0].$gt[0]" }, zero]]);
    expect(when("yields.y[0].$if[1].$ratio[1]")).toEqual([["$gt", { term: "yields.y[0].$if[0].$gt[0]" }, zero]]);
    expect(when("yields.y[1].$if[2].$ratio[1]")).toEqual([["$ge", { term: "yields.y[1].$if[0].$lt[0]" }, zero]]);
    expect(when("yields.y[2].$pow[0]")).toEqual([["$lt", { term: "yields.y[2].$pow[1]" }, zero]]);
    expect(Object.keys(d.terms as object)).toContain("requires.q.when[0].$gt[0]");
  });

  it("writes each accepted shape's number of dims, in the order written, a shape with none included", () => {
    const d = systemData(
      resolvedCase("contract: {for_some: {h: {domain: int}}, accepts: {x: [h, h], e: [], a: [[$add, h, 1]]}}\n"),
    );
    expect(Object.keys(d)).toEqual([
      "params",
      "variables",
      "accepts",
      "syms",
      "terms",
      "yields",
      "equations",
      "divisions",
      "checks",
      "requirements",
    ]);
    expect(Object.keys(d.accepts as object)).toEqual(["x", "e", "a"]);
    expect(Object.values(d.accepts as object).map(String)).toEqual(["2", "0", "1"]);
  });

  it("leaves rem: 0 out of a membership, and writes a $ceil's division as written, its term at at a $ceil", () => {
    const d = systemData(
      resolvedCase(
        "contract: {for_some: {h: {domain: int, mod: 4, rem: 0}}, accepts: {x: [h, [$ceil, [$ratio, h, 3]]]}}\n",
      ),
    );
    expect(d.variables).toEqual({ h: { domain: "int", mod: expect.anything() } });
    expect(d.divisions).toEqual([
      { at: "accepts.x[1]", dividend: { term: "accepts.x[1].$ceil[0]" }, divisor: expect.anything() },
    ]);
    expect(String((d.divisions as { divisor: unknown }[])[0]?.divisor)).toBe("1");
    expect((d.terms as Record<string, { apply: string }>)["accepts.x[1]"]?.apply).toBe("$ceil");
  });

  it("writes instances whenever the case does, and invocations only when it has one, each with its shapes", () => {
    const d = systemData(
      resolvedCase("contract: {params: {}, for_some: {h: {domain: int}}, accepts: {e: []}}\ninstances: {}\n"),
    );
    expect(d.instances).toEqual({});
    expect("invocations" in d).toBe(false);
    const e = systemData(
      resolvedCase("contract: {for_some: {h: {domain: int}}, accepts: {e: []}}\ninvocations: {i: {shapes: {e: []}}}\n"),
    );
    expect("instances" in e).toBe(false);
    expect(e.invocations).toEqual({ i: { shapes: { e: [] } } });
  });
});

/** The generated cases that resolve. */
const resolvable = arbCaseText.filter((text) => {
  const r = readCase(text);
  return r.ok && resolveCase(r.tree).ok;
});

describe("arbCaseText", () => {
  it("gives systems with guards of every kind, and accepted shapes of every form", async () => {
    const seen = new Set<string>();
    for (const text of await fc.sample(resolvable, { numRuns: 400, seed: 1 })) {
      const s = resolvedCase(text).system;
      const accepts = s.accepts.map((a) => a.dims.length);
      if (accepts.length > 1) seen.add("two accepted shapes");
      if (accepts.includes(0)) seen.add("an accepted shape with no dims");
      if (s.requires.some((q) => q.when.length > 0)) seen.add("a declared requirement's guard");
      for (const r of [...s.implied, ...s.call]) {
        for (const g of r.guards) {
          // A power's guard is at its exponent, `.$pow[1]`, which is its left side; the requirement is on its base,
          // `.$pow[0]`.
          if (
            g.at === g.lhs.at &&
            g.at.endsWith(".$pow[1]") &&
            r.at === `${g.at.slice(0, -".$pow[1]".length)}.$pow[0]`
          ) {
            seen.add("a power's base under its exponent's sign");
          }
          // An $if's guard is its condition, at `.$if[0]`; the requirement is in its then branch, `.$if[1]`, or its
          // else, `.$if[2]`.
          if (g.at.endsWith(".$if[0]")) {
            const branch = g.at.slice(0, -".$if[0]".length);
            if (r.at.startsWith(`${branch}.$if[1]`)) seen.add("an $if's then branch");
            if (r.at.startsWith(`${branch}.$if[2]`)) seen.add("an $if's else branch");
          }
        }
      }
    }
    expect([...seen].sort()).toEqual([
      "a declared requirement's guard",
      "a power's base under its exponent's sign",
      "an $if's else branch",
      "an $if's then branch",
      "an accepted shape with no dims",
      "two accepted shapes",
    ]);
    // Generous: under a loaded machine, 400 samples, each read and resolved twice, take far longer than vitest's 5 s.
  }, 120_000);
});

describe("loadSystem", () => {
  it("loads the spec's example, which runs as its case does", () => {
    const loaded = load(EXAMPLE_SYSTEM);
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    expect(compareResults(runCase(EXAMPLE, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);
  });

  it("writes and loads an ne as a number for one value, a list for several, and refuses any other list", () => {
    const text = `
contract: {for_some: {h: {domain: int, ge: 1, ne: [2, 3]}, g: {domain: rat, ne: 0}}, accepts: {x: [h, g]}}
invocations: {four: {shapes: {x: [4, 1]}}, three: {shapes: {x: [3, 1]}}}
`;
    const printed = printedSystem(text);
    expect(printed).toContain("variables: {h: {domain: int, ge: 1, ne: [2, 3]}, g: {domain: rat, ne: 0}}");
    const loaded = load(printed);
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    expect(compareResults(runCase(text, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);
    expect(loadError(printed.replace("ne: [2, 3]", "ne: [3]"))).toBe("system.variables.h.ne");
    expect(loadError(printed.replace("ne: [2, 3]", "ne: [3, 2]"))).toBe("system.variables.h.ne");
  });

  it("writes an instance with problems of its own as the list of them, and loads it back as invalid", () => {
    const text = `
contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}}, accepts: {a: [[$add, h, k]]}}
instances: {ok: {k: 2}, short: {}, word: {k: two}}
invocations: {fits: {instance: ok, shapes: {a: [3]}}, lost: {instance: word, shapes: {a: [3]}}}
`;
    const resolved = resolvedCase(text);
    const data = resolveStageData({ ok: true, resolved });
    expect((data.system as Record<string, unknown>).instances).toEqual({
      ok: { k: expect.anything() },
      short: [{ at: "$case.instances.short", code: "given_mismatch" }],
      word: [{ at: "$case.instances.word.k", code: "not_a_number" }],
    });
    const loaded = load(writeYaml(data));
    expect(loaded.ok && loaded.resolved.instances?.map((i) => i.kind)).toEqual(["values", "invalid", "invalid"]);
    if (!loaded.ok) return;
    expect(compareResults(runResolved(resolved, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);
    expect(runResolved(loaded.resolved, L0).instances).toMatchObject({ short: { outcome: "invalid" } });
  });

  it("loads an invalid stage's problems", () => {
    expect(load("outcome: invalid\nproblems: [{at: $case.instances, code: given_mismatch}]")).toEqual({
      ok: false,
      problems: [{ at: "$case.instances", code: "given_mismatch" }],
    });
  });

  it("takes the file as written: a changed equation changes the solve", () => {
    const text = `
contract: {for_some: {b: {domain: int}, c: {domain: int}}, accepts: {x: [b, c]}}
invocations: {i: {shapes: {x: [2, 3]}}}
`;
    const changed = printedSystem(text).replace(
      '{at: "accepts.x[1]", left: {given: "$accept.x[1]"}, right: c}',
      '{at: "accepts.x[1]", left: {given: "$accept.x[1]"}, right: b}',
    );
    const loaded = load(
      changed
        .replace("variables: {b: {domain: int}, c: {domain: int}}", "variables: {b: {domain: int}}")
        .replace("\n    - {at: for_some.c, of: c, membership: {domain: int}}", ""),
    );
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    expect(runResolved(loaded.resolved, L0).invocations).toEqual({
      i: {
        outcome: "rejected",
        failures: [{ check: "equality", at: "accepts.x[1]", value: expect.anything() }],
      },
    });
  });

  it("refuses a file it can't load, at the place that is wrong", () => {
    const good = printedSystem(RICH);
    expect(loadError(good)).toBe("(loaded)");
    expect(loadError(good.replace("args: [h, k]", "args: [h, z]"))).toBe("terms.let.s.$if[1].args[1]");
    expect(loadError(good.replace("time: parameter", "time: call"))).toMatch(
      /^system\.requirements|^system\.syms|terms/,
    );
    expect(loadError(good.replace("{name: s, be: {term: let.s}", "{name: s, be: m"))).toBe("system.syms[0].be");
    expect(loadError(good.replace('"accepts.x[1]", left: {given', '"accepts.x[1]", left: {gift'))).toBe(
      "system.equations[1].left.gift",
    );
    expect(loadError(good.replace("divisions:\n", "divisions:\n    - {at: x, dividend: h, divisor: 2}\n"))).toBe(
      "system.divisions",
    );
  });

  it("loads guards as relations over the file's operands, and refuses a guard written as text", () => {
    const good = printedSystem(GUARDS);
    const loaded = load(good);
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    const base = loaded.resolved.system.call.find((r) => r.at === "yields.y[2].$pow[0]");
    expect(base?.guards.map((g) => [g.rel, g.lhs.kind, g.lhs.at, g.rhs.kind])).toEqual([
      ["$lt", "op", "yields.y[2].$pow[1]", "const"],
    ]);
    const declared = loaded.resolved.system.requires[0];
    expect(declared?.when.map((g) => [g.rel, g.lhs.at, g.at])).toEqual([
      ["$gt", "requires.q.when[0].$gt[0]", "requires.q.when[0]"],
    ]);
    expect(compareResults(runCase(GUARDS, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);

    const asText = (from: string, to: string) => {
      expect(good).toContain(from);
      return loadError(good.replace(from, to));
    };
    expect(asText('when: [[$lt, {term: "yields.y[2].$pow[1]"}, 0]]', 'when: ["[$lt, [$sub, h, h], 0]"]')).toBe(
      "system.requirements[6].when[0]",
    );
    expect(
      asText(
        'membership: {domain: rat}\n      when: [[$gt, {term: "requires.q.when[0].$gt[0]"}, 0]]',
        'membership: {domain: rat}\n      when: ["[$gt, [$mul, h, 2], 0]"]',
      ),
    ).toBe("system.checks[2].when[0]");
    expect(
      asText('[[$gt, {term: "yields.y[0].$if[0].$gt[0]"}, 0]]', '[["?", {term: "yields.y[0].$if[0].$gt[0]"}, 0]]'),
    ).toBe("system.requirements[2].when[0]");
  });

  it("builds the accepted shapes from accepts, in the order written, a shape with no dims included", () => {
    const text = GUARDS.replace("accepts: {x: [h]}", "accepts: {x: [h], e: []}").replace(
      "shapes: {x: [3]}",
      "shapes: {x: [3], e: []}",
    );
    const good = printedSystem(text);
    expect(good).toContain("accepts: {x: 1, e: 0}");
    const loaded = load(good);
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    expect(loaded.resolved.system.accepts.map((a) => [a.name, a.dims.length])).toEqual([
      ["x", 1],
      ["e", 0],
    ]);
    expect(compareResults(runCase(text, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);

    const edit = (from: string, to: string) => {
      expect(good).toContain(from);
      return loadError(good.replace(from, to));
    };
    expect(edit("  accepts: {x: 1, e: 0}\n", "")).toBe("system.accepts");
    expect(edit("accepts: {x: 1, e: 0}", "accepts: {e: 0}")).toBe("system.equations[0].at");
    expect(edit("accepts: {x: 1, e: 0}", "accepts: {x: 0, e: 0}")).toBe("system.equations[0].at");
    expect(edit("accepts: {x: 1, e: 0}", "accepts: {x: 2, e: 0}")).toBe("system.equations");
    expect(edit("accepts: {x: 1, e: 0}", "accepts: {x: 1, e: -1}")).toBe("system.accepts.e");
    expect(edit("accepts: {x: 1, e: 0}", "accepts: {x: 1, e: 1/2}")).toBe("system.accepts.e");
    expect(edit("accepts: {x: 1, e: 0}", 'accepts: {x: "2/2", e: 0}')).toBe("(loaded)");
    expect(edit("accepts: {x: 1, e: 0}", "accepts: {x: 1, y: 0}")).toBe("system.yields.y");
    expect(edit("shapes: {x: [3], e: []}", "shapes: {x: [3]}")).toBe("system.invocations.three.shapes");
    expect(edit("shapes: {x: [3], e: []}", "shapes: {x: [3], e: [1]}")).toBe("system.invocations.three.shapes.e");
    expect(edit("shapes: {x: [3], e: []}", "shapes: {x: [3], e: [], z: []}")).toBe("system.invocations.three.shapes.z");
    expect(edit("{instance: i, shapes: {x: [3], e: []}}", "{instance: i}")).toBe("system.invocations.three.shapes");
  });

  it("loads a printed system as one that prints the same, and runs as its case does", async () => {
    await fc.assert(
      fc.property(resolvable, (text) => {
        const resolved = resolvedCase(text);
        const data = resolveStageData({ ok: true, resolved });
        const loaded = load(writeYaml(data));
        expect(loaded.ok).toBe(true);
        if (!loaded.ok) return;
        expect(compareStageData(data, resolveStageData({ ok: true, resolved: loaded.resolved }), FULL)).toEqual([]);
        expect(compareResults(runResolved(resolved, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);
      }),
      { numRuns: 200 },
    );
  }, 120_000);

  it("loads a printed system with opened divisions, which runs at L3 as its case does", async () => {
    const L3 = { level: "L3", extensions: [] } as const;
    await fc.assert(
      fc.property(arbL3CaseText, (text) => {
        const read = readCase(text);
        const r = read.ok ? resolveCase(read.tree) : undefined;
        fc.pre(r?.ok === true);
        const data = resolveStageData({ ok: true, resolved: r.resolved });
        const loaded = load(writeYaml(data));
        expect(loaded.ok).toBe(true);
        if (!loaded.ok) return;
        expect(compareStageData(data, resolveStageData({ ok: true, resolved: loaded.resolved }), FULL)).toEqual([]);
        expect(compareResults(runResolved(r.resolved, L3), runResolved(loaded.resolved, L3), FULL)).toEqual([]);
      }),
      { numRuns: 200 },
    );
  }, 120_000);
});

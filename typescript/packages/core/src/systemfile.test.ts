import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { compareResults, compareStageData, yamlToData } from "./compare.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { runCase, runResolved, writeYaml } from "./result.js";
import { LoadError, type LoadedStage, loadSystem, resolveStageData, systemData } from "./systemfile.js";
import { arbCaseText } from "./testing/arbitraries.js";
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
  accepts: {x: [(+ (* h tile) 2)]}
  yields: {y: [(div 64 tile)]}
instances:
  t32: {tile: 32}
`;

const EXAMPLE_SYSTEM = `
outcome: valid
system:
  params: {tile: {domain: int, ge: 1}}
  variables: {h: {domain: int, ge: 1}}
  syms: []
  terms:
    "contract.accepts.x[0]": {apply: +, args: [{term: "contract.accepts.x[0]/0"}, 2], time: call}
    "contract.accepts.x[0]/0": {apply: "*", args: [h, tile], time: call}
    "contract.yields.y[0]": {apply: div, args: [64, tile], time: parameter}
  yields: {y: [{term: "contract.yields.y[0]"}]}
  equations:
    - {at: "contract.accepts.x[0]", left: {given: "contract.accepts.x[0]"}, right: {term: "contract.accepts.x[0]"}}
  divisions: []
  checks:
    - {at: "contract.accepts.x[0]", of: {given: "contract.accepts.x[0]"}, membership: {domain: int, ge: 1}}
    - {at: contract.for_some.h, of: h, membership: {domain: int, ge: 1}}
  requirements:
    - {at: "contract.yields.y[0]", of: {term: "contract.yields.y[0]"}, membership: {domain: int, ge: 1}, time: parameter}
    - {at: "contract.yields.y[0]/1", of: tile, membership: {domain: rat, gt: 0}, time: parameter}
  instances:
    t32: {tile: 32}
`;

/** A case whose system has every kind of node: syms, an if, a comparison rule, a declared requirement, divisions. */
const RICH = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int}}
  let:
    s: (if (> k 0) (/ h k))
    m: {be: (mod h 4), domain: int, ge: 0}
  rules:
    tall: (>= h w)
    same: (= w (div h 4))
  requires: {q: {term: (ceil (/ h 2)), domain: int, when: [(> (* 2 k) 1)]}}
  accepts: {x: [h, w]}
  yields: {y: [s, m, (floor (/ h 4))]}
instances: {k2: {k: 2}}
invocations: {i: {instance: k2, shapes: {x: [8, 2]}}}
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
      "contract.let.m.be",
      "contract.let.s",
      "contract.let.s/1",
      "contract.requires.q.term",
      "contract.requires.q.term/0",
      "contract.requires.q.when[0]/0",
      "contract.rules.same/1",
      "contract.yields.y[2]",
      "contract.yields.y[2]/0",
    ]);
    expect((d.terms as Record<string, unknown>)["contract.let.s"]).toEqual({
      apply: "if",
      relation: [">", "k", expect.anything()],
      args: [{ term: "contract.let.s/1" }, expect.anything()],
      time: "call",
    });
    expect((d.terms as Record<string, unknown>)["contract.rules.same/1"]).toMatchObject({
      value: { quotient: "contract.let.m.be" },
    });
    expect((d.divisions as { at: string }[]).map((x) => x.at)).toEqual([
      "contract.let.m.be",
      "contract.requires.q.term",
      "contract.yields.y[2]",
    ]);
    expect((d.syms as object[])[1]).toEqual({
      name: "m",
      be: { term: "contract.let.m.be" },
      membership: { domain: "int", ge: expect.anything() },
      time: "call",
    });
  });

  it("lists checks and requirements by path, with guards printed", () => {
    const d = systemData(resolvedCase(RICH));
    expect((d.checks as { at: string }[]).map((c) => c.at)).toEqual([
      "contract.accepts.x[0]",
      "contract.accepts.x[1]",
      "contract.for_some.h",
      "contract.for_some.w",
      "contract.requires.q",
      "contract.rules.tall",
    ]);
    expect((d.checks as object[])[4]).toMatchObject({ when: ["(> (* 2 k) 1)"] });
    expect(d.requirements).toEqual([
      { at: "contract.let.m", of: "m", membership: { domain: "int", ge: expect.anything() }, time: "call" },
      {
        at: "contract.let.s/1/1",
        of: "k",
        membership: { domain: "rat", ne: expect.anything() },
        when: ["(> k 0)"],
        time: "parameter",
      },
      { at: "contract.yields.y[0]", of: "s", membership: { domain: "int", ge: expect.anything() }, time: "call" },
      { at: "contract.yields.y[1]", of: "m", membership: { domain: "int", ge: expect.anything() }, time: "call" },
      {
        at: "contract.yields.y[2]",
        of: { term: "contract.yields.y[2]" },
        membership: { domain: "int", ge: expect.anything() },
        time: "call",
      },
    ]);
  });
});

describe("loadSystem", () => {
  it("loads the spec's example, which runs as its case does", () => {
    const loaded = load(EXAMPLE_SYSTEM);
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    expect(compareResults(runCase(EXAMPLE, L0), runResolved(loaded.resolved, L0), FULL)).toEqual([]);
  });

  it("loads an invalid stage's problems", () => {
    expect(load("outcome: invalid\nproblems: [{at: instances, code: given_mismatch}]")).toEqual({
      ok: false,
      problems: [{ at: "instances", code: "given_mismatch" }],
    });
  });

  it("takes the file as written: a changed equation changes the solve", () => {
    const text = `
contract: {for_some: {b: {domain: int}, c: {domain: int}}, accepts: {x: [b, c]}}
invocations: {i: {shapes: {x: [2, 3]}}}
`;
    const changed = printedSystem(text).replace(
      '{at: "contract.accepts.x[1]", left: {given: "contract.accepts.x[1]"}, right: c}',
      '{at: "contract.accepts.x[1]", left: {given: "contract.accepts.x[1]"}, right: b}',
    );
    const loaded = load(
      changed
        .replace("variables: {b: {domain: int}, c: {domain: int}}", "variables: {b: {domain: int}}")
        .replace("\n    - {at: contract.for_some.c, of: c, membership: {domain: int}}", ""),
    );
    expect(loaded.ok).toBe(true);
    if (!loaded.ok) return;
    expect(runResolved(loaded.resolved, L0).invocations).toEqual({
      i: {
        outcome: "rejected",
        failures: [{ check: "equality", at: "contract.accepts.x[1]", value: expect.anything() }],
      },
    });
  });

  it("refuses a file it can't load, at the place that is wrong", () => {
    const good = printedSystem(RICH);
    expect(loadError(good)).toBe("(loaded)");
    expect(loadError(good.replace("args: [h, k]", "args: [h, z]"))).toBe("terms.contract.let.s/1.args[1]");
    expect(loadError(good.replace("time: parameter", "time: call"))).toMatch(
      /^system\.requirements|^system\.syms|terms/,
    );
    expect(loadError(good.replace("{name: s, be: {term: contract.let.s}", "{name: s, be: m"))).toBe(
      "system.syms[0].be",
    );
    expect(
      loadError(good.replace('"contract.accepts.x[1]", left: {given', '"contract.accepts.x[1]", left: {gift')),
    ).toBe("system.equations[1].left.gift");
    expect(loadError(good.replace("divisions:\n", "divisions:\n    - {at: x, dividend: h, divisor: 2}\n"))).toBe(
      "system.divisions",
    );
  });

  it("loads a printed system as one that prints the same, and runs as its case does", () => {
    const resolvable = arbCaseText.filter((text) => {
      const r = readCase(text);
      return r.ok && resolveCase(r.tree).ok;
    });
    fc.assert(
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
  });
});

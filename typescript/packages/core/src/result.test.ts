import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { compareResults, yamlToData } from "./compare.js";
import { Rat } from "./rational.js";
import { type ResultData, type ResultMap, runCase, writeYaml } from "./result.js";
import { arbRat } from "./testing/arbitraries.js";
import { isYamlFailure, readYaml } from "./yaml.js";

const FULL = { diagnostics: true, pruning: true };

function roundTrip(d: ResultMap): ResultData {
  const y = readYaml(writeYaml(d));
  if (isYamlFailure(y)) throw new Error(y.message);
  return yamlToData(y);
}

const arbData: fc.Arbitrary<ResultData> = fc.letrec<{ d: ResultData }>((tie) => ({
  d: fc.oneof(
    { depthSize: "small" },
    arbRat,
    fc.constant(Rat.of(2n ** 60n)),
    fc.constantFrom("valid", "contract.accepts.x[1]", "(< k 0)", "$values.pad", "(root)", "on", "n", "a: b", "#c"),
    fc.boolean(),
    fc.array(tie("d"), { maxLength: 4 }),
    fc.dictionary(fc.constantFrom("at", "y", "n", "value", "x_note", "outcome"), tie("d"), { maxKeys: 4 }),
  ),
})).d;

describe("writeYaml", () => {
  it("writes YAML that reads back as the same data", () => {
    fc.assert(
      fc.property(fc.dictionary(fc.constantFrom("a", "b", "on", "y"), arbData, { maxKeys: 4 }), (d) => {
        expect(compareResults(roundTrip(d), d, FULL)).toEqual([]);
      }),
    );
  });

  it("quotes paths with brackets, non-integers, and integers beyond 2^53 - 1", () => {
    expect(writeYaml({ at: "x[1]", value: Rat.of(3n, 2n), big: Rat.of(2n ** 53n) })).toBe(
      'at: "x[1]"\nvalue: "3/2"\nbig: "9007199254740992"\n',
    );
  });
});

describe("compareResults", () => {
  it("compares numbers by value, maps by key, and skips x_ keys and information-only fields", () => {
    const expected = { value: "20/2", x_note: "a", determination: { outcome: "beyond_profile", at: "p" } };
    const actual = { determination: { outcome: "beyond_profile", needs: { level: "L1" } }, value: Rat.of(10n) };
    expect(compareResults(expected, actual, FULL)).toEqual([]);
    expect(compareResults({ a: ["1"] }, { a: [Rat.of(1n), Rat.of(2n)] }, FULL)).toHaveLength(1);
  });

  it("skips what isn't guaranteed", () => {
    const expected = { problems: [{ at: "x", code: "syntax" }], template: { call: [{ at: "y", pruned: true }] } };
    const actual = { problems: [], template: { call: [{ at: "y" }] } };
    expect(compareResults(expected, actual, FULL).map((d) => d.at)).toEqual(["problems", "template.call.[0].pruned"]);
    expect(compareResults(expected, actual, { diagnostics: false, pruning: false })).toEqual([]);
  });
});

describe("runCase", () => {
  it("leaves invocations out of the result of a case with none", () => {
    const contract = "contract: {for_some: {b: {domain: int, ge: 1}}, accepts: {x: [b, (* b 2)]}}";
    for (const text of [contract, `${contract}\ninvocations: {}`]) {
      const r = runCase(text, { level: "L0", extensions: [] });
      expect(r.outcome).toBe("valid");
      expect(Object.keys(r)).not.toContain("invocations");
    }
  });

  it("refuses a case whose rule over constants alone doesn't hold, so no invocation runs", () => {
    const text =
      "contract: {for_some: {c: {domain: int}}, rules: {fails: (= 1 2)}, accepts: {a: [c]}}\ninvocations: {two: {shapes: {a: [2]}}}";
    expect(runCase(text, { level: "L0", extensions: [] })).toEqual({
      profile: { level: "L0", extensions: [] },
      outcome: "invalid",
      problems: [{ at: "contract.rules.fails", code: "never_holds" }],
    });
  });

  it("gives a whole result", () => {
    const text =
      "contract: {for_some: {b: {domain: int, ge: 2}}, accepts: {x: [b]}}\ninvocations: {i: {shapes: {x: [1]}}}";
    expect(writeYaml(runCase(text, { level: "L0", extensions: [] }))).toBe(
      [
        "profile: {level: L0, extensions: []}",
        "outcome: valid",
        "signature: {params: {}, rules: [], requires: []}",
        "determination: {outcome: solvable}",
        "template: {implied: [], determinacy: [], call: []}",
        "invocations:",
        "  i: {outcome: rejected, failures: [{check: membership, at: contract.for_some.b, value: 1}]}",
        "",
      ].join("\n"),
    );
  });
});

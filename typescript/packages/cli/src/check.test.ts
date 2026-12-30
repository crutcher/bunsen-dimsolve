import {
  compareProfiles,
  compareStageData,
  compareText,
  IMPLEMENTED,
  type Profile,
  parseProfileLabel,
  profileLabel,
  type ResultMap,
  readCaseNode,
  readYaml,
  runRead,
  strategy,
  type YEntry,
  type YNode,
} from "@caliper-contracts/core";
import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import {
  arbCaseText,
  arbDescriptionText,
  arbL1CaseText,
  arbL4CaseText,
  arbLabelText,
  arbLatentCaseText,
} from "../../core/src/testing/arbitraries.js";
import { type CorpusCheck, checkCorpus, checkPassed, corpusCounts, type Finding, place, resultKind } from "./check.js";
import { type CaseFolder, type CorpusFile, expectedResult, loadCase } from "./layout.js";
import { formatText, formatYaml } from "./report.js";
import { parseSelector, type Selector } from "./select.js";
import { allowedPins, BASE_CASE, caseFolderFiles, corpusOf } from "./testing/folders.js";

const FULL = { diagnostics: true, pruning: true, stages: true };
const L0: Profile = { level: "L0", extensions: [] };
const L1: Profile = { level: "L1", extensions: [] };
const LABEL = "One variable, times a parameter";

/** A corpus of the base case, `t/one`, blessed at its level, L1, with each file in `changes` replaced or removed. */
function corpus(changes: Record<string, string | undefined> = {}): CorpusFile[] {
  const files = caseFolderFiles(readYaml(BASE_CASE) as YNode, [L1], { index: true });
  for (const [path, text] of Object.entries(changes)) {
    if (text === undefined) files.delete(path);
    else files.set(path, text);
  }
  return corpusOf("t", new Map([["one", files]]));
}

/** A file of the base case's folder. */
function baseText(path: string): string {
  const text = corpus().find((f) => f.path === `t/one/${path}`)?.text;
  if (text === undefined) throw new Error(`the base case has no ${path}`);
  return text;
}

/** A base file's text, with `from` replaced by `to`, which must change it. */
function edit(path: string, from: string | RegExp, to: string): Record<string, string> {
  const text = baseText(path);
  const out = text.replace(from, to);
  if (out === text) throw new Error(`${path} has no ${from}`);
  return { [path]: out };
}

function check(
  changes: Record<string, string | undefined> = {},
  options: { guarantees?: typeof FULL; selectors?: string[]; only?: Finding["kind"][] } = {},
): CorpusCheck {
  return checkCorpus(corpus(changes), {
    implemented: IMPLEMENTED,
    guarantees: options.guarantees ?? FULL,
    selectors: (options.selectors ?? []).map((s) => parseSelector(s) as Selector),
    ...(options.only === undefined ? {} : { only: options.only }),
  });
}

/** Each of a check's findings, as `kind file: place (profile)`. */
function findings(c: CorpusCheck): string[] {
  return [...c.groups.flatMap((g) => g.findings), ...c.cases.flatMap((x) => x.findings)].map(
    (f) => `${f.kind} ${f.file}: ${f.place}${f.profile === undefined ? "" : ` (${f.profile})`}`,
  );
}

describe("checkCorpus", () => {
  it("passes a case blessed by this implementation, and counts it", () => {
    const c = check();
    expect(findings(c)).toEqual([]);
    expect(corpusCounts(c)).toEqual({
      cases: 1,
      passed: 1,
      differ: 0,
      malformed: 0,
      groupsMalformed: 0,
      skipped: 0,
      levelsChecked: 0,
      kinds: { index: 0, normalized: 0, resolved: 0, compiled: 0, level: 0, outcome: 0, report: 0 },
    });
    expect(checkPassed(c)).toBe(true);
  });

  it("reports a malformed folder as index, and compares it no further", () => {
    const c = check({
      ...edit("contract.yaml", "name: one", "name: two"),
      ...edit("compiled.yaml", "round: 1", "round: 2"),
    });
    expect(findings(c)).toEqual(["index contract.yaml: name"]);
    expect(c.cases[0]?.status).toBe("malformed");
    expect(checkPassed(c)).toBe(false);
  });

  it("reports a group whose index disagrees with its entries, and still compares the cases", () => {
    const files = corpus().map((f) =>
      f.path === "t/index.yaml" ? { ...f, text: "title: T\nentries: [one, two]\n" } : f,
    );
    const c = checkCorpus(files, { implemented: IMPLEMENTED, guarantees: FULL });
    expect(c.groups.map((g) => [g.group, g.malformed])).toEqual([
      [".", false],
      ["t", true],
    ]);
    expect(c.groups[1]?.findings).toEqual([
      {
        kind: "index",
        file: "index.yaml",
        place: "entries[1]",
        expected: "the name of a case or group",
        got: "two, no case or group",
      },
    ]);
    expect(corpusCounts(c)).toMatchObject({ passed: 1, groupsMalformed: 1 });
    expect(checkPassed(c)).toBe(false);
    expect(formatText(c)).toMatch(/\nt \(group\)\n {2}index\n {4}index.yaml: entries\[1\]: /);
    expect(formatText(c)).toMatch(/; 1 groups malformed; /);
    expect(formatYaml(c)).toContain('- {case: "t", kind: index, file: "index.yaml", at: {path: "entries[1]"}');
  });

  it("checks a case at the corpus's own folder, and a group's under a group, and reports the corpus's form", () => {
    const one = corpus().filter((f) => f.path.startsWith("t/one/"));
    const files = [
      { path: "index.yaml", text: "title: C\nentries: [g]\n" },
      { path: "g/index.yaml", text: "title: G\nentries: [h]\n" },
      { path: "g/h/index.yaml", text: "title: H\nentries: [one]\n" },
      ...one.map((f) => ({ ...f, path: f.path.replace(/^t\//, "g/h/") })),
      ...one.map((f) => ({ ...f, path: f.path.replace(/^t\//, "") })),
    ];
    const c = checkCorpus(files, { implemented: IMPLEMENTED, guarantees: FULL });
    expect(c.cases.map((x) => [x.id, x.status])).toEqual([
      ["g/h/one", "passed"],
      ["one", "passed"],
    ]);
    expect(findings(c)).toEqual(["index one/: (folder)", "index index.yaml: entries"]);
    expect(c.groups.map((g) => [g.group, g.malformed])).toEqual([
      [".", true],
      ["g", false],
      ["g/h", false],
    ]);
    // Under a selector, only the groups that hold a case it covers.
    const sel = checkCorpus(files, {
      implemented: IMPLEMENTED,
      guarantees: FULL,
      selectors: [parseSelector("g/h/*") as Selector],
    });
    expect(sel.groups.map((g) => g.group)).toEqual([".", "g", "g/h"]);
    expect(sel.cases.map((x) => x.id)).toEqual(["g/h/one"]);
  });

  it("reports normalized.yaml's differences as normalized, and its problems as report", () => {
    expect(
      findings(
        check(edit("normalized.yaml", "for_some: {b: {domain: int, ge: 1}}", "for_some: {b: {domain: int, ge: 2}}")),
      ),
    ).toEqual([
      "normalized normalized.yaml: contract.for_some.b.ge",
      // The system is resolved from normalized.yaml's tree, by stages.
      "resolved resolved.yaml: system.checks[1].membership.ge",
      "resolved resolved.yaml: system.variables.b.ge",
    ]);
    expect(
      findings(
        check(edit("normalized.yaml", `  name: one\n  label: "${LABEL}"\n`, `  label: "${LABEL}"\n  name: one\n`)),
      ),
    ).toContain("normalized normalized.yaml: contract (key order)");
    const read = {
      "contract.yaml": `{name: one, label: "${LABEL}", description: d, for_some: {b: {domain: rat}}, accepts: {x: [[$neg, b, off]]}}`,
    };
    const problems = (codes: string) => ({
      "normalized.yaml": `outcome: invalid\nproblems:\n${codes}`,
      "compiled.yaml": `outcome: invalid\nproblems:\n${codes}`,
      "resolved.yaml": undefined,
      "instances.yaml": undefined,
      "tests/fits.yaml": "name: fits\nlabel: fits\n",
      "tests/apart.yaml": undefined,
      "tests/unrun.yaml": undefined,
      "tests/index.yaml": undefined,
    });
    const right = '  - {at: "accepts.x[0]", code: arity}\n  - {at: "accepts.x[0].$neg[1]", code: reserved_name}\n';
    const wrong = '  - {at: "accepts.x[0]", code: arity}\n  - {at: "accepts.x[0].$neg[1]", code: syntax}\n';
    const files = (codes: string) => ({ ...read, ...problems(codes) });
    expect(findings(check(files(right)))).toEqual([]);
    // By stages, the result runs from normalized.yaml's problems; without, from the case document.
    expect(findings(check(files(wrong)))).toEqual(["report normalized.yaml: problems[1].code"]);
    expect(findings(check(files(wrong), { guarantees: { ...FULL, stages: false } }))).toEqual([
      "report compiled.yaml: problems[1].code",
    ]);
    expect(findings(check(files(wrong), { guarantees: { ...FULL, diagnostics: false } }))).toEqual([]);
  });

  it("reports resolved.yaml's differences, and a test's resolved, as resolved, and a file it can't load", () => {
    expect(findings(check(edit("resolved.yaml", 'time: call}\n    "yields', 'time: parameter}\n    "yields')))).toEqual(
      [
        "resolved resolved.yaml: system.terms.accepts.x[0].time",
        // The file doesn't print back as this implementation's system: it can't be loaded, and no result runs.
        "resolved resolved.yaml: system.terms.accepts.x[0].time",
      ],
    );
    expect(
      findings(
        check(
          edit(
            "tests/fits.yaml",
            "resolved: {instance: base, shapes: {x: [6]}}",
            "resolved: {instance: base, shapes: {x: [7]}}",
          ),
        ),
      ),
    ).toEqual([
      "resolved tests/fits.yaml: resolved.shapes.x[0]",
      // The result runs from the system loaded with each test's resolved: fits is given 7.
      "report tests/fits.yaml: expect.failures (L1)",
      "outcome tests/fits.yaml: expect.outcome (L1)",
      "outcome tests/fits.yaml: expect.shapes (L1)",
      "outcome tests/fits.yaml: expect.witness (L1)",
    ]);
  });

  it("reports compiled.yaml's differences as compiled, an instance's report as report, at each profile's place", () => {
    expect(findings(check(edit("compiled.yaml", "round: 1", "round: 2")))).toEqual([
      "compiled compiled.yaml: profiles.L1.determination.cases[0].bindings[0].round (L1)",
    ]);
    expect(findings(check(edit("compiled.yaml", "rules: []", "rules: [r]")))).toEqual([
      "compiled compiled.yaml: signature.rules (L1)",
    ]);
    const refusal = "zero: {outcome: refused, check: membership, at: $values.k, value: 0}";
    const wrong = "zero: {outcome: refused, check: membership, at: $values.k, value: 1}";
    expect(
      findings(
        check({
          "compiled.yaml": baseText("compiled.yaml").replaceAll(refusal, wrong),
        }),
      ),
    ).toEqual(["report compiled.yaml: profiles.L1.instances.zero.value (L1)"]);
  });

  it("reports a test's outcome, witness and shapes as outcome, and its failures as report, at its claim's place", () => {
    expect(findings(check(edit("tests/fits.yaml", "witness: {b: 3}", "witness: {b: 4}")))).toEqual([
      "outcome tests/fits.yaml: expect.witness.b (L1)",
    ]);
    expect(findings(check(edit("tests/apart.yaml", 'value: "7/2"', 'value: "7/3"')))).toEqual([
      "report tests/apart.yaml: expect.failures[0].value (L1)",
    ]);
    expect(
      findings(check(edit("tests/fits.yaml", "\nexpect:", "\nexcept: {L1: {outcome: rejected}}\nexpect:"))),
    ).toEqual([
      "outcome tests/fits.yaml: except.L1.outcome (L1)",
      "outcome tests/fits.yaml: except.L1.shapes (L1)",
      "outcome tests/fits.yaml: except.L1.witness (L1)",
    ]);
    const noDiagnostics = { guarantees: { ...FULL, diagnostics: false } };
    expect(findings(check(edit("tests/apart.yaml", 'value: "7/2"', 'value: "7/3"'), noDiagnostics))).toEqual([]);
  });

  it("without stages, neither reads nor compares the stage files, and runs from the case document", () => {
    const noStages = { guarantees: { ...FULL, stages: false } };
    const c = check(
      {
        ...edit("normalized.yaml", "ge: 1}}", "ge: 2}}"),
        ...edit("resolved.yaml", "accepts: {x: 1}", "accepts: {x: 2}"),
        ...edit("compiled.yaml", "round: 1", "round: 2"),
      },
      noStages,
    );
    expect(findings(c)).toEqual([]);
    expect(findings(check(edit("tests/fits.yaml", "witness: {b: 3}", "witness: {b: 4}"), noStages))).toEqual([
      "outcome tests/fits.yaml: expect.witness.b (L1)",
    ]);
  });

  it("skips a pinned profile beyond this implementation's, with its reason, and counts it", () => {
    const more = "  L1-symbolic:\n    determination: {outcome: solvable}\n    template: {implied: [], call: []}\n";
    const compiled = baseText("compiled.yaml");
    const c = check({ "compiled.yaml": `${compiled}${more}` });
    expect(findings(c)).toEqual([]);
    expect(c.cases[0]?.skipped).toEqual([
      { label: "L1-symbolic", reason: "the profile L1-symbolic is beyond this implementation's, L5-latent" },
    ]);
    expect(corpusCounts(c).skipped).toBe(1);
    expect(formatText(c)).toMatch(/\n {2}skipped\n {4}L1-symbolic: the profile L1-symbolic is beyond/);
  });

  it("checks only the parts the selectors name, and reports only the kinds --only names", () => {
    const changes = {
      ...edit("compiled.yaml", "round: 1", "round: 2"),
      ...edit("tests/fits.yaml", "witness: {b: 3}", "witness: {b: 4}"),
      ...edit("tests/apart.yaml", 'value: "7/2"', 'value: "7/3"'),
    };
    const all = findings(check(changes));
    expect(all).toHaveLength(3);
    expect(findings(check(changes, { selectors: ["t/*:compiled/L0"] }))).toEqual([]);
    expect(findings(check(changes, { selectors: ["t/*:compiled/L1"] }))).toHaveLength(1);
    expect(findings(check(changes, { selectors: ["t/one:tests/f*"] }))).toEqual([
      "outcome tests/fits.yaml: expect.witness.b (L1)",
    ]);
    expect(findings(check(changes, { selectors: ["t/one:normalized", "t/one:resolved"] }))).toEqual([]);
    expect(findings(check(changes, { selectors: ["t/{one,two}"] }))).toEqual(all);
    expect(check(changes, { selectors: ["u/*"] }).unmatched).toEqual(["u/*"]);
    const only = check(changes, { only: ["report"] });
    expect(findings(only)).toEqual(["report tests/apart.yaml: expect.failures[0].value (L1)"]);
    expect(corpusCounts(only).kinds).toMatchObject({ compiled: 0, outcome: 0, report: 1 });
  });

  it("writes its report as text, and as YAML for an agent", () => {
    const c = check(edit("tests/fits.yaml", "witness: {b: 3}", "witness: {b: 4}"));
    expect(formatText(c)).toBe(
      [
        "profile: L5-latent",
        "guarantees: diagnostics, pruning, stages",
        "strategies: reference (select first)",
        "t/one",
        "  outcome",
        "    tests/fits.yaml: expect.witness.b (at L1): expected 4, got 3",
        "1 cases: 0 passed, 1 differ, 0 malformed; 0 groups malformed; 0 profiles skipped; 0 levels checked, not proven (up to L5-latent)",
        "differences: index 0, normalized 0, resolved 0, compiled 0, level 0, outcome 1, report 0",
        "",
      ].join("\n"),
    );
    const y = formatYaml(c);
    expect(y).toContain(
      '- {case: "t/one", test: "fits", kind: outcome, file: "tests/fits.yaml", at: {profile: "L1", path: "expect.witness.b"}, expected: "4", got: "3"}',
    );
    const items = readYaml(y);
    expect(items).toMatchObject({ kind: "seq", items: [{ kind: "map" }] });
  });
});

/** A corpus of one case, `t/<name>`, from a case document's text, blessed at `pins`, with `level` written. */
function corpusAt(text: string, pins: readonly Profile[], level?: string): CorpusFile[] {
  const doc = readYaml(text) as YNode;
  const name = (/name: (\w+)/.exec(text) as RegExpExecArray)[1] as string;
  const files = caseFolderFiles(doc, pins, { index: false, ...(level === undefined ? {} : { level }) });
  return corpusOf("t", new Map([[name, files]]));
}

/** A product of two unknowns against one dim: undetermined wherever a profile reaches it, and solved by none. */
const PRODUCT_CASE = `contract:
  name: product
  label: A product of two unknowns
  description: Two variables, one dim.
  for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}
  accepts: {x: [[$mul, h, w]]}
`;

describe("checkCorpus, a case's level", () => {
  const run = (files: CorpusFile[]) => checkCorpus(files, { implemented: IMPLEMENTED, guarantees: FULL });

  it("proves a level it reaches below it, and counts no level as only checked", () => {
    const c = run(corpus());
    expect(findings(c)).toEqual([]);
    expect(c.cases[0]?.level).toBe("proven");
    expect(corpusCounts(c).levelsChecked).toBe(0);
  });

  it("reports a case solvable below its level, at each profile immediately below it", () => {
    // The base case is solvable at L1: written at L2, and pinned there, it is solvable immediately below.
    const c = run(corpus(edit("compiled.yaml", /level: L1\n([\s\S]*) {2}L1:/, "level: L2\n$1  L2:")));
    expect(findings(c)).toEqual(["level compiled.yaml: level (L1)"]);
    expect(c.cases[0]?.findings[0]).toMatchObject({
      expected: "beyond_profile, immediately below the level, L2",
      got: "solvable",
    });
    expect(c.cases[0]?.status).toBe("differ");
    expect(checkPassed(c)).toBe(false);
    expect(formatText(c)).toMatch(/\nt\/one\n {2}level\n {4}compiled.yaml: level \(at L1\): expected beyond_profile/);
    expect(
      corpusCounts(run(corpus(edit("compiled.yaml", /level: L1\n([\s\S]*) {2}L1:/, "level: L2\n$1  L2:")))).kinds.level,
    ).toBe(1);
  });

  it("reports a level it reaches that is not pinned", () => {
    // Pinned at L0 alone, where it is beyond profile, the form allows L2 as its level; but L2 is this
    // implementation's to prove, so it is pinned, and the case is solvable at L1, immediately below it.
    const c = run(corpusAt(BASE_CASE, [L0], "L2"));
    expect(findings(c)).toEqual(["level compiled.yaml: level", "level compiled.yaml: level (L1)"]);
    expect(c.cases[0]?.findings[0]?.expected).toBe("a pin at the level, L2, which this implementation reaches");
  });

  it("checks never at its own profile, where the case must not be solvable, and counts it as not proven", () => {
    const product = run(corpusAt(PRODUCT_CASE, [L0]));
    expect(findings(product)).toEqual([]);
    expect(product.cases[0]?.level).toBe("checked");
    expect(corpusCounts(product).levelsChecked).toBe(1);
    expect(formatText(product)).toMatch(/; 1 levels checked, not proven \(up to L5-latent\)\n/);
    // The base case, written as never and pinned where it isn't solvable, is solvable at this implementation's own.
    const base = run(corpusAt(BASE_CASE, [L0], "never"));
    expect(findings(base)).toEqual(["level compiled.yaml: level (L5-latent)"]);
    expect(base.cases[0]?.findings[0]?.expected).toBe("a determination that isn't solvable, since the level is never");
    expect(base.cases[0]?.level).toBe("checked");
  });

  it("checks a level beyond its own profile at its own profile, and counts it as not proven", () => {
    const monomial = run(corpusAt(PRODUCT_CASE, [L0], "L2-monomial"));
    expect(findings(monomial)).toEqual([]);
    expect(monomial.cases[0]?.level).toBe("checked");
    const base = run(corpusAt(BASE_CASE, [L0], "L1-symbolic"));
    expect(findings(base)).toEqual(["level compiled.yaml: level (L5-latent)"]);
  });

  it("reports a malformed level as index, and proves nothing", () => {
    const c = run(corpus(edit("compiled.yaml", "level: L1", "level: L0")));
    expect(findings(c)).toEqual(["index compiled.yaml: profiles.L1"]);
    expect(c.cases[0]?.level).toBeUndefined();
    const untested = run(
      corpus({
        "tests/fits.yaml": undefined,
        "tests/apart.yaml": undefined,
        "tests/unrun.yaml": undefined,
        "tests/index.yaml": undefined,
      }),
    );
    expect(findings(untested)).toEqual(["index tests/: (folder)"]);
  });

  it("proves the level only where the selectors cover what the results share", () => {
    const changes = edit("compiled.yaml", /level: L1\n([\s\S]*) {2}L1:/, "level: L2\n$1  L2:");
    expect(findings(check(changes, { selectors: ["t/one:tests"] }))).toEqual([]);
    expect(findings(check(changes, { selectors: ["t/one:compiled"] }))).toEqual(["level compiled.yaml: level (L1)"]);
    expect(findings(check(changes, { only: ["outcome"] }))).toEqual([]);
  });
});

describe("place and resultKind", () => {
  it("write a path as a place, and give a result's difference its kind", () => {
    expect(place(["cases", "[0]", "bindings", "[1]"], ["profiles", "L2"])).toBe("profiles.L2.cases[0].bindings[1]");
    expect(place([])).toBe("(root)");
    expect(resultKind(["determination", "free"])).toBe("report");
    expect(resultKind(["determination", "outcome"])).toBe("compiled");
    expect(resultKind(["instances", "zero", "check"])).toBe("report");
    expect(resultKind(["instances", "zero", "outcome"])).toBe("compiled");
    expect(resultKind(["invocations", "fits", "shapes", "y"])).toBe("outcome");
    expect(resultKind(["invocations", "apart", "forced", "h"])).toBe("report");
    expect(resultKind(["problems", "[0]", "at"])).toBe("report");
  });
});

// ---------------------------------------------------------------------------------------------------------------
// The law: a case's files, read and assembled, give back the case document and the results of its single document.

const PROFILES: readonly Profile[] = [
  "L0",
  "L1",
  "L2",
  "L3",
  "L4",
  "L5",
  "L2-latent",
  "L3-latent",
  "L4-latent",
  "L5-latent",
]
  .map((l) => parseProfileLabel(l) as Profile)
  .sort(compareProfiles);

function str(key: string, value: YNode): YEntry {
  return { key: { kind: "str", value: key }, text: key, value };
}

/**
 * A case document, its contract named, labelled and described, from the generators of the core's laws, sometimes
 * made invalid at read, or given an instance with a problem of its own; its invocations in a random order, which an
 * index gives, or in their names' order where there is none; and the profiles it is pinned at.
 */
const arbFolderCase = fc
  .record({
    text: fc.oneof(arbCaseText, arbL1CaseText, arbL4CaseText, arbLatentCaseText),
    mutation: fc.constantFrom("none", "none", "none", "dim", "instance"),
    label: arbLabelText,
    description: arbDescriptionText,
    index: fc.boolean(),
    reverse: fc.boolean(),
    profiles: fc.subarray([...PROFILES], { minLength: 1 }),
    testLabels: fc.array(arbLabelText, { minLength: 4, maxLength: 4 }),
    claim: fc.boolean(),
  })
  .map((g) => {
    let text = g.text;
    if (g.mutation === "dim") text = text.replace("accepts: {x: [", "accepts: {x: [off, ");
    if (g.mutation === "instance") text = text.replace("instances: {i: {", "instances: {i: {zz: 1, ");
    const y = readYaml(text) as YNode;
    if (y.kind !== "map") throw new Error("a case is a map");
    const entries = y.entries.map((e) => {
      if (e.text === "contract" && e.value.kind === "map") {
        const own = [
          str("name", { kind: "str", value: "generated" }),
          str("label", { kind: "str", value: g.label }),
          str("description", { kind: "str", value: g.description }),
        ];
        return str("contract", { kind: "map", entries: [...own, ...e.value.entries] });
      }
      if (e.text === "invocations" && e.value.kind === "map") {
        let inv = [...e.value.entries];
        if (g.reverse) inv.reverse();
        if (!g.index) inv = inv.sort((a, b) => compareText(a.text, b.text));
        return str("invocations", { kind: "map", entries: inv });
      }
      return e;
    });
    const names = new Map<string, string>();
    const testLabel = (name: string) => {
      if (!names.has(name)) names.set(name, g.testLabels[names.size % g.testLabels.length] as string);
      return names.get(name) as string;
    };
    return {
      doc: { kind: "map", entries } as YNode,
      label: g.label,
      profiles: g.profiles,
      index: g.index,
      testLabel,
      claim: g.claim,
    };
  });

/**
 * A result with its first run test's outcome at `label` claimed to be a bare rejection: a claim this implementation
 * doesn't give, so that a test's outcome differs between profiles, and its file has an `except`.
 */
function claimRejected(at: string | undefined) {
  return (label: string, result: ResultMap): ResultMap => {
    const invocations = result.invocations as ResultMap | undefined;
    if (label !== at || invocations === undefined) return result;
    const name = Object.keys(invocations).find((n) => (invocations[n] as ResultMap).outcome !== "not_run");
    if (name === undefined) return result;
    return { ...result, invocations: { ...invocations, [name]: { outcome: "rejected" } } };
  };
}

/** Whether a call can run where a result is: its determination is solvable, and it has no instance, or one instantiated. */
function callRuns(r: ResultMap): boolean {
  if ((r.determination as ResultMap | undefined)?.outcome !== "solvable") return false;
  const instances = Object.values((r.instances ?? {}) as ResultMap);
  return instances.length === 0 || instances.some((i) => (i as ResultMap).outcome === "instantiated");
}

describe("a case's folder", () => {
  it("assembles back to its single document and its results, and passes the corpus's check", async () => {
    const seen = {
      invalid: 0,
      valid: 0,
      run: 0,
      notRun: 0,
      except: 0,
      index: 0,
      ordered: 0,
      altered: 0,
      untested: 0,
      checked: 0,
      proven: 0,
    };
    await fc.assert(
      fc.property(arbFolderCase, ({ doc, profiles: candidates, index, testLabel, claim }) => {
        // The pins the corpus allows of the candidates: the level, and above it only where the result changes.
        const profiles = allowedPins(doc, candidates);
        // Sometimes, a claim at the last profile that differs from what this implementation gives.
        const alter = claimRejected(claim ? profileLabel(profiles[profiles.length - 1] as Profile) : undefined);
        const files = caseFolderFiles(doc, profiles, { index, testLabel, alter });
        const folder: CaseFolder = { groups: ["t"], name: "generated", id: "t/generated", files };
        const l = loadCase(folder);
        // A case with no test where a call can run at a pin breaks the form: a test is needed there.
        const read = readCaseNode(doc);
        const callable = profiles.find((p) => callRuns(runRead(read, p)));
        const tested = doc.kind === "map" && doc.entries.some((e) => e.text === "invocations");
        if (!tested && callable !== undefined) {
          const expected = `a test, since a call can run at ${profileLabel(callable)}`;
          expect(l.issues).toEqual([{ file: "tests/", place: "(folder)", expected, got: "none" }]);
          seen.untested++;
          return;
        }
        expect(l.issues).toEqual([]);
        const c = l.loaded;
        if (c === undefined) throw new Error("malformed");
        expect(c.document).toEqual(doc);

        const pinned = c.compiled.outcome === "invalid" ? [undefined] : c.compiled.profiles;
        for (const p of pinned) {
          const profile = p?.profile ?? IMPLEMENTED;
          const expected = expectedResult(c, p, profile);
          const single = alter(profileLabel(profile), runRead(read, profile));
          expect(compareStageData(expected.result, single, FULL)).toEqual([]);
          for (const claim of expected.claims.values()) {
            if ("notRun" in claim) seen.notRun++;
            else if (claim.place.startsWith("except")) seen.except++;
            else seen.run++;
          }
        }
        seen[c.compiled.outcome]++;
        if (files.has("tests/index.yaml")) seen.index++;
        else if (c.tests.length > 1) seen.ordered++;

        const check = checkCorpus(corpusOf("t", new Map([["generated", files]])), {
          implemented: IMPLEMENTED,
          guarantees: FULL,
          target: { strategies: [strategy("reference")], select: "first" },
        });
        // The check passes, but for each difference in the claim made at the last profile, a test's outcome.
        const altered = profiles.length > 0 ? profileLabel(profiles[profiles.length - 1] as Profile) : "";
        for (const f of check.cases.flatMap((x) => x.findings)) {
          expect(f.profile, formatText(check)).toBe(altered);
          expect(["outcome", "report"], formatText(check)).toContain(f.kind);
          expect(f.place, formatText(check)).toMatch(new RegExp(`^(expect|except\\.${altered})\\.`));
          seen.altered++;
        }
        expect(corpusCounts(check).malformed + corpusCounts(check).groupsMalformed).toBe(0);
        // A valid case's level is proven below it, or checked at this implementation's own profile.
        const level = check.cases[0]?.level;
        expect(level === undefined).toBe(c.compiled.outcome === "invalid");
        if (level !== undefined) seen[level]++;
      }),
      { numRuns: 200 },
    );
    // Valid cases and invalid ones; tests that run, and tests that don't; tests ordered by an index and by name; a
    // claim this implementation doesn't give, found; a case with no test where one is needed; and levels proven and
    // checked. A claim in an except needs two pins whose results differ, both above the level, which the generated
    // cases seldom give: the unit tests above take that path.
    const { except: _, ...covered } = seen;
    for (const [k, n] of Object.entries(covered)) expect(n, `${k}: ${JSON.stringify(seen)}`).toBeGreaterThan(0);
  }, 60_000);
});

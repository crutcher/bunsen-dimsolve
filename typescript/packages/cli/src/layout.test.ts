import { isYamlFailure, type Profile, readYaml, type YNode } from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import {
  assembleDocument,
  type CaseFolder,
  checkTopicIndex,
  corpusTopics,
  expectedResult,
  type IndexIssue,
  loadCase,
  testOrder,
} from "./layout.js";
import { BASE_CASE, caseFolderFiles, flowText } from "./testing/folders.js";

const L0: Profile = { level: "L0", extensions: [] };
const L1: Profile = { level: "L1", extensions: [] };

/** The base case's folder, blessed at L0 and L1, with a tests/INDEX.md. */
function base(): Map<string, string> {
  return caseFolderFiles(readYaml(BASE_CASE) as YNode, [L0, L1], { index: true });
}

function folder(files: ReadonlyMap<string, string>, name = "one"): CaseFolder {
  return { topic: "t", name, id: `t/${name}`, files };
}

/** The base folder, with each file in `changes` replaced, or removed where it is `undefined`. */
function changed(changes: Record<string, string | undefined>): Map<string, string> {
  const files = base();
  for (const [path, text] of Object.entries(changes)) {
    if (text === undefined) files.delete(path);
    else files.set(path, text);
  }
  return files;
}

/** A base file's text, with `from` replaced by `to`, which must change it. */
function edit(path: string, from: string | RegExp, to: string): Record<string, string> {
  const text = base().get(path) as string;
  const out = text.replace(from, to);
  if (out === text) throw new Error(`${path} has no ${from}`);
  return { [path]: out };
}

function issuesOf(changes: Record<string, string | undefined>, name = "one"): IndexIssue[] {
  return [...loadCase(folder(changed(changes), name)).issues];
}

/** Each issue as `file: place`. */
function where(changes: Record<string, string | undefined>, name = "one"): string[] {
  return issuesOf(changes, name).map((i) => `${i.file}: ${i.place}`);
}

describe("corpusTopics", () => {
  it("sorts files into topics and cases by folder, and leaves the root's files out", () => {
    const topics = corpusTopics([
      { path: "README.md", text: "" },
      { path: "b/INDEX.md", text: "i" },
      { path: "b/two/contract.yaml", text: "c" },
      { path: "b/two/tests/t.yaml", text: "t" },
      { path: "b/notes.txt", text: "" },
      { path: "a/one/contract.yaml", text: "" },
    ]);
    expect(topics.map((t) => [t.name, t.index, t.stray, t.cases.map((c) => [c.id, [...c.files.keys()]])])).toEqual([
      ["a", undefined, [], [["a/one", ["contract.yaml"]]]],
      ["b", "i", ["notes.txt"], [["b/two", ["contract.yaml", "tests/t.yaml"]]]],
    ]);
  });
});

describe("assembleDocument", () => {
  it("gives the case document: the contract, the instances, and an invocation for each test, in index order", () => {
    const doc = assembleDocument(base());
    expect(isYamlFailure(doc)).toBe(false);
    expect(flowText(doc as YNode)).toBe(flowText(readYaml(BASE_CASE) as YNode));
  });

  it("orders the tests by name without an index, and by name where the index doesn't list them exactly", () => {
    expect(testOrder(changed({ "tests/INDEX.md": undefined }))).toEqual(["apart", "fits", "unrun"]);
    expect(testOrder(changed({ "tests/INDEX.md": "* [fits](fits.yaml) - fits\n" }))).toEqual([
      "apart",
      "fits",
      "unrun",
    ]);
    expect(testOrder(base())).toEqual(["fits", "apart", "unrun"]);
  });

  it("leaves out instances and invocations a folder doesn't have, and gives a test's invocation what it has", () => {
    const doc = assembleDocument(
      new Map([
        ["contract.yaml", "for_some: {}"],
        ["tests/t.yaml", "name: t\ngiven: {x: [1]}"],
        ["tests/u.yaml", "name: u\ninstance: i"],
      ]),
    );
    expect(flowText(doc as YNode)).toBe(
      "{contract: {for_some: {}}, invocations: {t: {shapes: {x: [1]}}, u: {instance: i}}}\n",
    );
  });

  it("gives the first hand-written file that YAML can't read as the failure, read's yaml at $case", () => {
    const doc = assembleDocument(changed({ "tests/apart.yaml": "a: 1\na: 2\n" }));
    expect(isYamlFailure(doc)).toBe(true);
  });
});

describe("loadCase", () => {
  it("loads a well-formed folder: its tests in order, its pinned profiles, its stage files", () => {
    const { loaded, issues, label } = loadCase(folder(base()));
    expect(issues).toEqual([]);
    expect(label).toBe("One variable, times a parameter");
    expect(loaded?.tests.map((t) => [t.name, t.expect !== undefined, t.resolved !== undefined])).toEqual([
      ["fits", true, true],
      ["apart", true, true],
      ["unrun", false, true],
    ]);
    expect(loaded?.compiled.profiles.map((p) => p.label)).toEqual(["L0", "L1"]);
    expect(loaded?.readProblems).toBeUndefined();
  });

  it("assembles each pinned profile's result, with each test's claim, or not_run", () => {
    const c = loadCase(folder(base())).loaded;
    if (c === undefined) throw new Error("malformed");
    const [l0, l1] = c.compiled.profiles;
    expect(expectedResult(c, l0, L0).result.invocations).toBeUndefined();
    const r = expectedResult(c, l1, L1);
    expect(Object.keys(r.result)).toEqual([
      "profile",
      "outcome",
      "signature",
      "determination",
      "template",
      "instances",
      "invocations",
    ]);
    expect(r.result.invocations).toMatchObject({ fits: { outcome: "accepted" }, unrun: { outcome: "not_run" } });
    expect([...r.claims]).toEqual([
      ["fits", { place: "expect" }],
      ["apart", { place: "expect" }],
      ["unrun", { notRun: true }],
    ]);
  });

  it("takes a test's except entry for its profile over its expect", () => {
    const c = loadCase(
      folder(changed(edit("tests/fits.yaml", /\nexpect:/, "\nexcept: {L1: {outcome: rejected}}\nexpect:"))),
    ).loaded;
    if (c === undefined) throw new Error("malformed");
    const r = expectedResult(c, c.compiled.profiles[1], L1);
    expect(r.result.invocations).toMatchObject({ fits: { outcome: "rejected" } });
    expect(r.claims.get("fits")).toEqual({ place: "except.L1" });
  });

  it("requires contract.yaml, normalized.yaml and compiled.yaml, and resolved.yaml where read has no problems", () => {
    expect(where({ "contract.yaml": undefined })).toEqual(["contract.yaml: (file)"]);
    expect(where({ "normalized.yaml": undefined })).toEqual(["normalized.yaml: (file)"]);
    expect(where({ "compiled.yaml": undefined })).toEqual(["compiled.yaml: (file)"]);
    expect(where({ "resolved.yaml": undefined })).toContain("resolved.yaml: (file)");
  });

  it("refuses resolved.yaml where read has problems", () => {
    const normalized = "outcome: invalid\nproblems:\n  - {at: for_some.b, code: wrong_kind}\n";
    const compiled = "outcome: invalid\nproblems:\n  - {at: for_some.b, code: wrong_kind}\n";
    const tests = {
      "tests/fits.yaml": "name: fits\nlabel: fits\n",
      "tests/apart.yaml": undefined,
      "tests/unrun.yaml": undefined,
      "tests/INDEX.md": undefined,
    };
    expect(where({ "normalized.yaml": normalized, "compiled.yaml": compiled, ...tests })).toEqual([
      "resolved.yaml: (file)",
    ]);
    expect(
      where({ "normalized.yaml": normalized, "compiled.yaml": compiled, "resolved.yaml": undefined, ...tests }),
    ).toEqual([]);
  });

  it("refuses a file the layout doesn't name, and a stage file that YAML can't read", () => {
    expect(where({ "notes.md": "" })).toEqual(["notes.md: (file)"]);
    expect(where({ "tests/deep/t.yaml": "" })).toEqual(["tests/deep/t.yaml: (file)"]);
    expect(where({ "compiled.yaml": "a: [" })).toEqual(["compiled.yaml: (file)"]);
  });

  it("requires the contract's name to be its folder's, and a label and a description by the text rules", () => {
    expect(issuesOf({}, "two")).toEqual([{ file: "contract.yaml", place: "name", expected: '"two"', got: '"one"' }]);
    expect(where(edit("contract.yaml", /label: "[^"]*", /, ""))).toEqual(["contract.yaml: label"]);
    expect(where(edit("contract.yaml", /label: "[^"]*"/, `label: "${"x".repeat(81)}"`))).toEqual([
      "contract.yaml: label",
    ]);
    expect(where(edit("contract.yaml", /description: "[^"]*"/, "description: 3"))).toEqual([
      "contract.yaml: description",
    ]);
    expect(where(edit("contract.yaml", /description: "[^"]*"/, 'description: "a\\tb"'))).toEqual([
      "contract.yaml: description",
    ]);
    expect(where({ "contract.yaml": "[1, 2]" })).toEqual(["contract.yaml: (file)"]);
  });

  it("doesn't hold to the form a contract's name, label or description at which normalized.yaml holds a problem", () => {
    const refused = (at: string) => ({
      "normalized.yaml": `outcome: invalid\nproblems:\n  - {at: ${at}, code: text_form}\n`,
      "compiled.yaml": `outcome: invalid\nproblems:\n  - {at: ${at}, code: text_form}\n`,
      "resolved.yaml": undefined,
      "tests/fits.yaml": "name: fits\nlabel: fits\n",
      "tests/apart.yaml": "name: apart\nlabel: apart\n",
      "tests/unrun.yaml": "name: unrun\nlabel: unrun\n",
    });
    const long = edit("contract.yaml", /label: "[^"]*"/, `label: "${"x".repeat(81)}"`);
    expect(where({ ...long, ...refused("label") })).toEqual([]);
    expect(where({ ...long, ...refused("description") })).toEqual(["contract.yaml: label"]);
    expect(loadCase(folder(changed({ ...long, ...refused("label") }))).label).toBeUndefined();
    expect(where({ ...refused("name") }, "two")).toEqual([]);
    expect(where({ ...refused("$case.contract"), "contract.yaml": "[1]" })).toEqual([]);
    // A contract.yaml that YAML can't read: only where read gives yaml, at $case.
    expect(where({ ...refused("$case"), "contract.yaml": "a: 1\na: 2\n" })).toEqual([]);
    expect(where({ ...refused("label"), "contract.yaml": "a: 1\na: 2\n" })).toEqual(["contract.yaml: (file)"]);
  });

  it("requires a test's name to be its file's, a label, and no key a test doesn't have", () => {
    expect(where(edit("tests/fits.yaml", "name: fits", "name: fit"))).toEqual(["tests/fits.yaml: name"]);
    expect(where(edit("tests/fits.yaml", "label: fits\n", ""))).toEqual(["tests/fits.yaml: label"]);
    expect(where(edit("tests/fits.yaml", "label: fits\n", "label: fits\ncolour: red\n"))).toEqual([
      "tests/fits.yaml: colour",
    ]);
    expect(where(edit("tests/fits.yaml", "label: fits\n", "label: fits\ndescription: [1]\n"))).toEqual([
      "tests/fits.yaml: description",
    ]);
    expect(where({ "tests/fits.yaml": "[1]" })).toEqual(["tests/fits.yaml: (file)"]);
    expect(where({ "tests/fits.yaml": "a: 1\na: 2\n" })).toEqual(["tests/fits.yaml: (file)"]);
  });

  it("requires expect exactly where a test runs, resolved exactly where the case resolves, and except only where it runs", () => {
    expect(issuesOf(edit("tests/fits.yaml", /expect:.*\n/, ""))).toEqual([
      { file: "tests/fits.yaml", place: "expect", expected: "expect, since the test runs at L1", got: "none" },
    ]);
    expect(where({ "tests/unrun.yaml": `${base().get("tests/unrun.yaml")}expect: {outcome: not_run}\n` })).toEqual([
      "tests/unrun.yaml: expect",
    ]);
    expect(where(edit("tests/fits.yaml", /resolved:.*\n/, ""))).toEqual(["tests/fits.yaml: resolved"]);
    expect(where(edit("tests/fits.yaml", /\nexpect:/, "\nexcept: {L2: {outcome: accepted}}\nexpect:"))).toEqual([
      "tests/fits.yaml: except.L2",
    ]);
    expect(where(edit("tests/fits.yaml", /\nexpect:/, "\nexcept: {L0: {outcome: accepted}}\nexpect:"))).toEqual([
      "tests/fits.yaml: except.L0",
    ]);
    expect(where(edit("tests/fits.yaml", /\nexpect:/, "\nexcept: [L1]\nexpect:"))).toEqual(["tests/fits.yaml: except"]);
  });

  it("refuses a test's resolved where the case doesn't resolve", () => {
    const resolved = "outcome: invalid\nproblems:\n  - {at: for_some.b, code: never_holds}\n";
    const compiled = "outcome: invalid\nproblems:\n  - {at: for_some.b, code: never_holds}\n";
    const out = where({ "resolved.yaml": resolved, "compiled.yaml": compiled });
    expect(out).toEqual([
      "tests/fits.yaml: expect",
      "tests/fits.yaml: resolved",
      "tests/apart.yaml: expect",
      "tests/apart.yaml: resolved",
      "tests/unrun.yaml: resolved",
    ]);
  });

  it("requires tests/INDEX.md to agree with the tests both ways, a line each, in its form", () => {
    const index = (text: string) => where({ "tests/INDEX.md": text });
    const lines = base().get("tests/INDEX.md") as string;
    expect(index(lines.replace("* [apart](apart.yaml) - apart\n", ""))).toEqual(["tests/INDEX.md: (file)"]);
    expect(index(`${lines}* [lost](lost.yaml) - lost\n`)).toEqual(["tests/INDEX.md: line 4"]);
    expect(index(`${lines}* [fits](fits.yaml) - fits\n`)).toEqual(["tests/INDEX.md: line 4"]);
    expect(index(lines.replace("- apart", "- Apart"))).toEqual(["tests/INDEX.md: line 2"]);
    expect(index(lines.replace("(apart.yaml)", "(apart/)"))).toEqual([
      "tests/INDEX.md: line 2",
      "tests/INDEX.md: (file)",
    ]);
    expect(index(`# Tests\n${lines}`)).toEqual(["tests/INDEX.md: line 1"]);
    expect(index(`\n${lines}\n`)).toEqual([]);
  });

  it("requires compiled.yaml to hold what its outcome needs, its profiles' labels in profile order", () => {
    const compiled = base().get("compiled.yaml") as string;
    const c = (text: string) => where({ "compiled.yaml": text });
    expect(c("[]")).toEqual(["compiled.yaml: (file)"]);
    expect(c(`${compiled}colour: red\n`)).toEqual(["compiled.yaml: colour"]);
    expect(c(compiled.replace("outcome: valid", "outcome: fine"))).toEqual(["compiled.yaml: outcome"]);
    expect(c(compiled.replace(/profiles:[\s\S]*/, ""))).toEqual(["compiled.yaml: profiles"]);
    expect(c(`${compiled}problems: []\n`)).toEqual(["compiled.yaml: problems"]);
    expect(c(compiled.replace("  L1:", "  L1-fast:"))).toEqual(["compiled.yaml: profiles.L1-fast"]);
    expect(c(compiled.replace("  L1:", "  L1-latent-monomial:"))).toEqual([
      "compiled.yaml: profiles.L1-latent-monomial",
    ]);
    const swapped = compiled.replace("  L0:", "  LX:").replace("  L1:", "  L0:").replace("  LX:", "  L1:");
    expect(c(swapped)).toEqual(["compiled.yaml: profiles.L0"]);
    expect(c(compiled.replace("    template:", "    colour: red\n    template:"))).toEqual([
      "compiled.yaml: profiles.L0.colour",
    ]);
  });
});

describe("checkTopicIndex", () => {
  const topic = (index: string | undefined, stray: string[] = []) => ({
    name: "t",
    index,
    stray,
    cases: [folder(base(), "one"), folder(base(), "two")],
  });
  const labels = new Map<string, string | undefined>([
    ["one", "One"],
    ["two", undefined],
  ]);
  const good = "* [one](one/) - One\n* [two](two/) - anything\n";

  it("passes an index that lists each case once, with its label, where the case holds one to the form", () => {
    expect(checkTopicIndex(topic(good), labels)).toEqual([]);
  });

  it("refuses a missing index, a case not listed, a line that names no case, a wrong label, and a stray file", () => {
    const at = (t: ReturnType<typeof topic>) => checkTopicIndex(t, labels).map((i) => `${i.file}: ${i.place}`);
    expect(at(topic(undefined))).toEqual(["INDEX.md: (file)"]);
    expect(at(topic("* [one](one/) - One\n"))).toEqual(["INDEX.md: (file)"]);
    expect(at(topic(`${good}* [three](three/) - Three\n`))).toEqual(["INDEX.md: line 3"]);
    expect(checkTopicIndex(topic(good.replace("- One", "- one")), labels)).toEqual([
      { file: "INDEX.md", place: "line 1", expected: "One", got: "one" },
    ]);
    expect(at(topic(good, ["notes.md"]))).toEqual(["notes.md: (file)"]);
    expect(at(topic(good.replace("(one/)", "(one)")))).toEqual(["INDEX.md: line 1", "INDEX.md: (file)"]);
  });
});

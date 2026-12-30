import { isYamlFailure, type Profile, readYaml, type YNode } from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import {
  assembleDocument,
  type CaseFolder,
  type CorpusFile,
  checkGroup,
  corpusCases,
  corpusGroups,
  corpusTree,
  expectedResult,
  type GroupFolder,
  type IndexIssue,
  loadCase,
  testOrder,
} from "./layout.js";
import { BASE_CASE, caseFolderFiles, flowText, indexText } from "./testing/folders.js";

const L1: Profile = { level: "L1", extensions: [] };

/** The base case's folder, blessed at its level, L1, with a tests/index.yaml. */
function base(): Map<string, string> {
  return caseFolderFiles(readYaml(BASE_CASE) as YNode, [L1], { index: true });
}

function folder(files: ReadonlyMap<string, string>, name = "one"): CaseFolder {
  return { groups: ["t"], name, id: `t/${name}`, files };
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

describe("corpusTree", () => {
  it("sorts files into groups and cases by folder, leaving out a group's other files and hidden ones", () => {
    const root = corpusTree([
      { path: "README.md", text: "" },
      { path: "index.yaml", text: "r" },
      { path: "b/index.yaml", text: "i" },
      { path: "b/two/contract.yaml", text: "c" },
      { path: "b/two/tests/t.yaml", text: "t" },
      { path: "b/two/tests/index.yaml", text: "o" },
      { path: "b/notes.txt", text: "" },
      { path: "b/.hidden/contract.yaml", text: "" },
      { path: "a/one/contract.yaml", text: "" },
      { path: "a/deep/inner/three/contract.yaml", text: "" },
      { path: "a/deep/inner/three/index.yaml", text: "" },
    ]);
    const shape = (g: GroupFolder): unknown => [
      g.id,
      g.index,
      g.entries.map((e) =>
        e.kind === "case" ? [e.folder.id, e.folder.groups, [...e.folder.files.keys()]] : shape(e.group),
      ),
    ];
    expect(shape(root)).toEqual([
      ".",
      "r",
      [
        [
          "a",
          undefined,
          [
            [
              "a/deep",
              undefined,
              [
                [
                  "a/deep/inner",
                  undefined,
                  [["a/deep/inner/three", ["a", "deep", "inner"], ["contract.yaml", "index.yaml"]]],
                ],
              ],
            ],
            ["a/one", ["a"], ["contract.yaml"]],
          ],
        ],
        ["b", "i", [["b/two", ["b"], ["contract.yaml", "tests/t.yaml", "tests/index.yaml"]]]],
      ],
    ]);
  });

  it("gives a case at the corpus's own folder an id of its name alone", () => {
    const root = corpusTree([{ path: "one/contract.yaml", text: "" }]);
    expect(corpusCases(root).map((c) => [c.id, c.groups])).toEqual([["one", []]]);
  });

  it("orders groups and cases by the indexes, then those an index doesn't name, by name", () => {
    const root = corpusTree([
      { path: "index.yaml", text: indexText("C", ["b", "a"]) },
      { path: "a/index.yaml", text: indexText("A", ["z", "y"]) },
      { path: "a/x/contract.yaml", text: "" },
      { path: "a/y/contract.yaml", text: "" },
      { path: "a/z/contract.yaml", text: "" },
      { path: "b/index.yaml", text: "[not, a, map]" },
      { path: "b/q/contract.yaml", text: "" },
      { path: "b/p/contract.yaml", text: "" },
      { path: "b/g/index.yaml", text: indexText("G", ["r"]) },
      { path: "b/g/r/contract.yaml", text: "" },
    ]);
    expect(corpusGroups(root).map((g) => g.id)).toEqual([".", "b", "b/g", "a"]);
    expect(corpusCases(root).map((c) => c.id)).toEqual(["b/g/r", "b/p", "b/q", "a/z", "a/y", "a/x"]);
  });
});

describe("checkGroup", () => {
  /** A corpus of groups `l0`, with the case `rounds`, and `levels`, with the group `l3`, with the case `known`. */
  function files(changes: Record<string, string | undefined> = {}): CorpusFile[] {
    const all = new Map<string, string>([
      ["index.yaml", indexText("The corpus", ["l0", "levels"])],
      ["l0/index.yaml", indexText("L0", ["rounds"])],
      ["l0/README.md", "# L0\n"],
      ["l0/rounds/contract.yaml", ""],
      ["levels/index.yaml", indexText("Levels", ["l3"])],
      ["levels/l3/index.yaml", indexText("L3", ["known"])],
      ["levels/l3/known/contract.yaml", ""],
    ]);
    for (const [path, text] of Object.entries(changes)) {
      if (text === undefined) all.delete(path);
      else all.set(path, text);
    }
    return [...all].map(([path, text]) => ({ path, text }));
  }

  /** Each group's issues, as `group: file: place`. */
  function at(changes: Record<string, string | undefined> = {}): string[] {
    return corpusGroups(corpusTree(files(changes))).flatMap((g) =>
      checkGroup(g).map((i) => `${g.id}: ${i.file}: ${i.place}`),
    );
  }

  it("passes groups two deep, each index naming its cases and groups once", () => {
    expect(at()).toEqual([]);
    expect(corpusCases(corpusTree(files())).map((c) => c.id)).toEqual(["l0/rounds", "levels/l3/known"]);
  });

  it("requires an index's entries to agree with its folders both ways", () => {
    expect(at({ "l0/index.yaml": indexText("L0", []) })).toEqual(["l0: index.yaml: entries"]);
    expect(at({ "l0/index.yaml": indexText("L0", ["rounds", "lost"]) })).toEqual(["l0: index.yaml: entries[1]"]);
    const twice = corpusGroups(corpusTree(files({ "l0/index.yaml": indexText("L0", ["rounds", "rounds"]) })));
    expect(checkGroup(twice.find((g) => g.id === "l0") as GroupFolder)).toEqual([
      { file: "index.yaml", place: "entries[1]", expected: "rounds named once", got: "rounds named again" },
    ]);
    expect(at({ "index.yaml": indexText("The corpus", ["levels"]) })).toEqual([".: index.yaml: entries"]);
    // A group is an entry as a case is.
    expect(at({ "levels/index.yaml": indexText("Levels", []) })).toEqual(["levels: index.yaml: entries"]);
  });

  it("requires a group's index.yaml, a map with only a title, one line, and entries, a list of names", () => {
    expect(at({ "l0/index.yaml": undefined })).toEqual(["l0: index.yaml: (file)"]);
    expect(at({ "l0/index.yaml": "entries: [rounds]\n" })).toEqual(["l0: index.yaml: title"]);
    expect(at({ "l0/index.yaml": 'title: "two\\nlines"\nentries: [rounds]\n' })).toEqual(["l0: index.yaml: title"]);
    expect(at({ "l0/index.yaml": "title: [L0]\nentries: [rounds]\n" })).toEqual(["l0: index.yaml: title"]);
    expect(at({ "l0/index.yaml": `title: "${"x".repeat(81)}"\nentries: [rounds]\n` })).toEqual([
      "l0: index.yaml: title",
    ]);
    expect(at({ "l0/index.yaml": "title: L0\n" })).toEqual(["l0: index.yaml: entries"]);
    expect(at({ "l0/index.yaml": "title: L0\nentries: rounds\n" })).toEqual(["l0: index.yaml: entries"]);
    expect(at({ "l0/index.yaml": "title: L0\nentries: [rounds, 3]\n" })).toEqual(["l0: index.yaml: entries[1]"]);
    expect(at({ "l0/index.yaml": "title: L0\nentries: [rounds]\nlabel: L0\n" })).toEqual(["l0: index.yaml: label"]);
    // An index with no list of entries is not compared with the folder's entries.
    expect(at({ "l0/index.yaml": "[rounds]" })).toEqual(["l0: index.yaml: (file)"]);
    expect(at({ "l0/index.yaml": "title: a\ntitle: b\nentries: [rounds]\n" })).toEqual(["l0: index.yaml: (file)"]);
  });

  it("refuses a case in the corpus's own folder: its entries are groups", () => {
    const out = at({ "index.yaml": indexText("The corpus", ["l0", "levels", "stray"]), "stray/contract.yaml": "" });
    expect(out).toEqual([".: stray/: (folder)"]);
  });

  it("refuses a group more than two deep, and a group's name that breaks the rules of a name", () => {
    const deep = {
      "levels/l3/index.yaml": indexText("L3", ["known", "more"]),
      "levels/l3/more/index.yaml": indexText("More", ["four"]),
      "levels/l3/more/four/contract.yaml": "",
    };
    expect(at(deep)).toEqual(["levels/l3/more: (folder): (path)"]);
    expect(corpusCases(corpusTree(files(deep))).map((c) => c.id)).toContain("levels/l3/more/four");
    expect(
      at({ "index.yaml": indexText("The corpus", ["l0", "levels", "Bad"]), "Bad/index.yaml": indexText("B", []) }),
    ).toEqual(["Bad: (folder): name"]);
    expect(
      at({ "index.yaml": indexText("The corpus", ["l0", "levels", "class"]), "class/index.yaml": indexText("C", []) }),
    ).toEqual(["class: (folder): name"]);
  });
});

describe("assembleDocument", () => {
  it("gives the case document: the contract, the instances, and an invocation for each test, in index order", () => {
    const doc = assembleDocument(base());
    expect(isYamlFailure(doc)).toBe(false);
    expect(flowText(doc as YNode)).toBe(flowText(readYaml(BASE_CASE) as YNode));
  });

  it("orders the tests by tests/index.yaml, then those it doesn't name, by name; by name without one", () => {
    expect(testOrder(base())).toEqual(["fits", "apart", "unrun"]);
    expect(testOrder(changed({ "tests/index.yaml": undefined }))).toEqual(["apart", "fits", "unrun"]);
    expect(testOrder(changed({ "tests/index.yaml": "entries: [unrun, lost, unrun]\n" }))).toEqual([
      "unrun",
      "apart",
      "fits",
    ]);
    expect(testOrder(changed({ "tests/index.yaml": "[fits]" }))).toEqual(["apart", "fits", "unrun"]);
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
    const { loaded, issues } = loadCase(folder(base()));
    expect(issues).toEqual([]);
    expect(loaded?.tests.map((t) => [t.name, t.expect !== undefined, t.resolved !== undefined])).toEqual([
      ["fits", true, true],
      ["apart", true, true],
      ["unrun", false, true],
    ]);
    expect(loaded?.compiled.profiles.map((p) => p.label)).toEqual(["L1"]);
    expect(loaded?.compiled.level).toEqual({ kind: "profile", label: "L1", profile: L1 });
    expect(loaded?.readProblems).toBeUndefined();
  });

  it("assembles each pinned profile's result, with each test's claim, or not_run", () => {
    const c = loadCase(folder(base())).loaded;
    if (c === undefined) throw new Error("malformed");
    const r = expectedResult(c, c.compiled.profiles[0], L1);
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
    const r = expectedResult(c, c.compiled.profiles[0], L1);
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
      "tests/index.yaml": undefined,
    };
    expect(where({ "normalized.yaml": normalized, "compiled.yaml": compiled, ...tests })).toEqual([
      "resolved.yaml: (file)",
    ]);
    expect(
      where({ "normalized.yaml": normalized, "compiled.yaml": compiled, "resolved.yaml": undefined, ...tests }),
    ).toEqual([]);
  });

  it("leaves out a file the layout doesn't name, and refuses a stage file that YAML can't read", () => {
    expect(where({ "notes.md": "" })).toEqual([]);
    expect(where({ "tests/deep/t.yaml": "" })).toEqual([]);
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

  it("requires tests/index.yaml to be a map with only entries, which agree with the tests both ways", () => {
    const index = (text: string) => where({ "tests/index.yaml": text });
    expect(index("entries: [fits, apart, unrun]\n")).toEqual([]);
    expect(index("entries: [unrun, apart, fits]\n")).toEqual([]);
    expect(index("entries: [fits, unrun]\n")).toEqual(["tests/index.yaml: entries"]);
    expect(issuesOf({ "tests/index.yaml": "entries: [fits, apart, unrun, lost]\n" })).toEqual([
      { file: "tests/index.yaml", place: "entries[3]", expected: "the name of a test", got: "lost, no test" },
    ]);
    expect(index("entries: [fits, apart, fits, unrun]\n")).toEqual(["tests/index.yaml: entries[2]"]);
    expect(index("entries: [fits, apart, unrun, 3]\n")).toEqual(["tests/index.yaml: entries[3]"]);
    expect(index("title: Tests\nentries: [fits, apart, unrun]\n")).toEqual(["tests/index.yaml: title"]);
    // An index with no list of entries is not compared with the tests.
    expect(index("entries: fits\n")).toEqual(["tests/index.yaml: entries"]);
    expect(index("{}")).toEqual(["tests/index.yaml: entries"]);
    expect(index("[fits, apart, unrun]")).toEqual(["tests/index.yaml: (file)"]);
    expect(index("entries: [fits\n")).toEqual(["tests/index.yaml: (file)"]);
  });

  it("reads no test from tests/index.yaml, and no file the layout doesn't name", () => {
    const { loaded } = loadCase(folder(changed({ "tests/INDEX.md": "* [fits](fits.yaml) - fits\n" })));
    expect(loaded?.tests.map((t) => t.name)).toEqual(["fits", "apart", "unrun"]);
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
    const before = compiled.replace("  L1:", `  L2: ${OTHER_ENTRY}\n  L1:`);
    expect(c(before)).toEqual(["compiled.yaml: profiles.L1"]);
    expect(c(compiled.replace("    template:", "    colour: red\n    template:"))).toEqual([
      "compiled.yaml: profiles.L1.colour",
    ]);
  });
});

/** A pin's entry, in flow style, unlike any the base case's determination gives. */
const OTHER_ENTRY = "{determination: {outcome: solvable}, template: {implied: [], call: []}}";

/** A beyond_profile pin's entry, with what it needs. */
const beyond = (needs: string) =>
  `{determination: {outcome: beyond_profile, needs: {level: ${needs}, extensions: []}, at: "accepts.x[0]"}, template: {implied: [], call: []}, instances: {base: {outcome: instantiated}, zero: {outcome: refused, check: membership, at: $values.k, value: 0}}}`;

describe("loadCase, a case's level", () => {
  const compiled = () => base().get("compiled.yaml") as string;
  /** The base case, less the tests that run, for a case pinned where none runs: only unrun, of the refused instance. */
  const untested = { "tests/fits.yaml": undefined, "tests/apart.yaml": undefined, "tests/index.yaml": undefined };
  const c = (text: string, more: Record<string, string | undefined> = {}) =>
    issuesOf({ "compiled.yaml": text, ...more }).map((i) => `${i.file}: ${i.place}: ${i.expected}`);

  it("requires a valid case's level, first, a profile's label or never, and an invalid case's none", () => {
    expect(compiled()).toMatch(/^level: L1\noutcome: valid\n/);
    expect(c(compiled().replace("level: L1\n", ""))).toEqual(["compiled.yaml: level: level, since the case is valid"]);
    expect(c(compiled().replace("level: L1\n", "level: L9\n"))).toEqual([
      "compiled.yaml: level: a profile's label, or never",
    ]);
    expect(c(compiled().replace("level: L1\n", "level: [L1]\n"))).toEqual([
      "compiled.yaml: level: a profile's label, or never",
    ]);
    expect(c(compiled().replace("level: L1\noutcome: valid\n", "outcome: valid\nlevel: L1\n"))).toEqual([
      "compiled.yaml: level: level, first",
    ]);
    const invalid = "level: L1\noutcome: invalid\nproblems:\n  - {at: for_some.b, code: never_holds}\n";
    const resolved = "outcome: invalid\nproblems:\n  - {at: for_some.b, code: never_holds}\n";
    const untested = {
      "resolved.yaml": resolved,
      "tests/fits.yaml": undefined,
      "tests/apart.yaml": undefined,
      "tests/unrun.yaml": undefined,
      "tests/index.yaml": undefined,
    };
    expect(c(invalid, untested)).toEqual(["compiled.yaml: level: no level, since the case is invalid"]);
    expect(c(invalid.replace("level: L1\n", ""), untested)).toEqual([]);
  });

  it("refuses a pin below the level", () => {
    const below = compiled().replace("profiles:\n", `profiles:\n  L0: ${beyond("L1")}\n`);
    expect(c(below)).toEqual(["compiled.yaml: profiles.L0: a pin at or above the case's level, L1"]);
    // A level that is neither below a pin nor above it, pinned: L2-latent is not below L3.
    const apart = compiled()
      .replace("level: L1", "level: L2-latent")
      .replace("  L1:", "  L2-latent:")
      .concat(`  L3: ${OTHER_ENTRY}\n`);
    expect(c(apart)).toContain("compiled.yaml: profiles.L3: a pin at or above the case's level, L2-latent");
  });

  it("requires the determination at the level to be solvable", () => {
    const text = compiled()
      .replace("level: L1", "level: L0")
      .replace(/ {2}L1:[\s\S]*/, `  L0: ${beyond("L1")}\n`);
    expect(c(text, untested)).toContain(
      "compiled.yaml: profiles.L0.determination.outcome: solvable, at the case's level",
    );
  });

  it("refuses, where the level is not pinned, a pin above it, a solvable pin, and no pin at all", () => {
    // L0 is not pinned, and L1, above it, is.
    expect(c(compiled().replace("level: L1", "level: L0"))).toEqual([
      "compiled.yaml: profiles.L1: no pin above the case's level, L0, since it is not pinned there",
    ]);
    // never, pinned where the case is solvable.
    expect(c(compiled().replace("level: L1", "level: never"))).toEqual([
      "compiled.yaml: profiles.L1.determination.outcome: a determination that isn't solvable, below the case's level, never",
    ]);
    // A level beyond every pin, pinned at none.
    const none = compiled()
      .replace("level: L1", "level: L5-monomial")
      .replace(/profiles:[\s\S]*/, "profiles: {}\n");
    expect(c(none)).toEqual([
      "compiled.yaml: profiles: a pin below the case's level, L5-monomial, since it is not pinned there",
    ]);
    // A level no implementation reaches, pinned where the profiles below get to.
    const unpinned = compiled()
      .replace("level: L1", "level: L5-monomial")
      .replace(/ {2}L1:[\s\S]*/, `  L0: ${beyond("L1")}\n`);
    expect(c(unpinned, untested)).toEqual([]);
  });

  it("refuses a pin whose result is the same as a pin's below it, a needs or an at alone no change", () => {
    const same = compiled().replace(/\n {2}L1:([\s\S]*)/, (_, rest: string) => `\n  L1:${rest}  L2:${rest}`);
    expect(c(same)).toEqual(["compiled.yaml: profiles.L2: a result that changes from L1's, a pin below it"]);
    // Neither L2-latent nor L3 is below the other, so the two may agree.
    expect(c(`${compiled()}  L2-latent: ${OTHER_ENTRY}\n  L3: ${OTHER_ENTRY}\n`)).toEqual([]);
    const needs = compiled()
      .replace("level: L1", "level: never")
      .replace(/ {2}L1:[\s\S]*/, `  L0: ${beyond("L1")}\n  L1: ${beyond("L2")}\n`);
    expect(c(needs, untested)).toEqual(["compiled.yaml: profiles.L1: a result that changes from L0's, a pin below it"]);
    expect(
      c(
        needs
          .replace("L2, extensions", "L1, extensions")
          .replace(
            /(L1: .*)\{base: \{outcome: instantiated\}/,
            "$1{base: {outcome: refused, check: rule, at: rules.r}",
          ),
        untested,
      ),
    ).toEqual([]);
  });

  it("requires a test where a call can run at a pin", () => {
    const noTests = {
      "tests/fits.yaml": undefined,
      "tests/apart.yaml": undefined,
      "tests/unrun.yaml": undefined,
      "tests/index.yaml": undefined,
    };
    expect(issuesOf(noTests)).toEqual([
      { file: "tests/", place: "(folder)", expected: "a test, since a call can run at L1", got: "none" },
    ]);
    // No call can run where the one instance with a result is refused.
    const refused = compiled().replace(
      "base: {outcome: instantiated}",
      "base: {outcome: refused, check: rule, at: rules.r}",
    );
    expect(issuesOf({ ...noTests, "compiled.yaml": refused })).toEqual([]);
  });
});

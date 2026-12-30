// The guide's template, checked against a corpus: what it reads, and each reference to what isn't there failing
// with its name. Run by `pnpm test`, before every build.
import assert from "node:assert/strict";
import { describe, it } from "vitest";
import { type CaseRefs, GuideError, readGuide } from "./guide.ts";

const CASES: Record<string, CaseRefs> = {
  "levels/l0/conv_forward": { tests: ["fits"], profiles: ["L0"] },
  "levels/l4/abs_split": { tests: ["one_solution", "two_solutions"], profiles: ["L3", "L4"] },
  "levels/l3/conv_backward": { tests: [], profiles: ["L3"] },
};
const lookup = (id: string): CaseRefs | undefined => CASES[id];

/** The problems of a guide that fails, or a failed assertion where it reads. */
function problems(text: string): readonly string[] {
  try {
    readGuide(text, lookup);
  } catch (e) {
    assert.ok(e instanceof GuideError, String(e));
    return e.problems;
  }
  assert.fail("the guide was read");
}

describe("readGuide", () => {
  it("reads chapters in order, with whole cases and selections", () => {
    const chapters = readGuide(
      [
        "- id: first",
        "  title: First",
        "  intro: Some *Markdown*.",
        "  cases:",
        "    - levels/l0/conv_forward",
        "    - {case: levels/l4/abs_split, tests: [two_solutions, one_solution], at: L4}",
        "- {id: second, title: Second, cases: [{case: levels/l3/conv_backward, at: L3}, {case: levels/l4/abs_split, tests: [one_solution]}]}",
      ].join("\n"),
      lookup,
    );
    assert.deepEqual(chapters, [
      {
        id: "first",
        title: "First",
        intro: "Some *Markdown*.",
        cases: [
          { case: "levels/l0/conv_forward", tests: undefined, at: undefined },
          { case: "levels/l4/abs_split", tests: ["two_solutions", "one_solution"], at: "L4" },
        ],
      },
      {
        id: "second",
        title: "Second",
        intro: undefined,
        cases: [
          { case: "levels/l3/conv_backward", tests: undefined, at: "L3" },
          { case: "levels/l4/abs_split", tests: ["one_solution"], at: undefined },
        ],
      },
    ]);
  });

  it("fails on a case that isn't in the corpus, naming it", () => {
    assert.deepEqual(problems("- {id: a, title: A, cases: [levels/l0/conv_forward, docs/nope]}"), [
      "chapter `a`, case 2: no case `docs/nope` in the corpus",
    ]);
    assert.deepEqual(problems("- {id: a, title: A, cases: [{case: l9/gone, at: L0}]}"), [
      "chapter `a`, case 1: no case `l9/gone` in the corpus",
    ]);
  });

  it("fails on a test that isn't the case's, naming it", () => {
    assert.deepEqual(problems("- {id: a, title: A, cases: [{case: levels/l4/abs_split, tests: [one_solution, three]}]}"), [
      "chapter `a`, case 1: no test `three` in `levels/l4/abs_split` (it has one_solution, two_solutions)",
    ]);
    assert.deepEqual(problems("- {id: a, title: A, cases: [{case: levels/l3/conv_backward, tests: [fits]}]}"), [
      "chapter `a`, case 1: no test `fits` in `levels/l3/conv_backward` (it has none)",
    ]);
  });

  it("fails on a profile the case isn't pinned at, naming it", () => {
    assert.deepEqual(problems("- {id: a, title: A, cases: [{case: levels/l4/abs_split, at: L2}]}"), [
      "chapter `a`, case 1: `levels/l4/abs_split` is not pinned at profile `L2` (it is pinned at L3, L4)",
    ]);
    assert.deepEqual(problems("- {id: a, title: A, cases: [{case: levels/l0/conv_forward, at: L0-latent}]}"), [
      "chapter `a`, case 1: `levels/l0/conv_forward` is not pinned at profile `L0-latent` (it is pinned at L0)",
    ]);
  });

  it("gives every problem at once, and its message names each", () => {
    const text = "- {id: a, title: A, cases: [docs/nope, {case: levels/l4/abs_split, tests: [six], at: L5}]}";
    assert.equal(problems(text).length, 3);
    assert.throws(
      () => readGuide(text, lookup, "docs/guide.yaml"),
      (e: Error) => {
        assert.match(e.message, /^docs\/guide\.yaml: 3 problems:/);
        for (const name of ["docs/nope", "six", "L5"]) assert.ok(e.message.includes(`\`${name}\``), name);
        return true;
      },
    );
  });

  it("fails on the template's shape: ids, titles, keys and lists", () => {
    assert.deepEqual(problems("{id: a}"), ["the guide is a list of chapters"]);
    assert.deepEqual(problems("- {id: index, title: A, cases: []}"), [
      "chapter 1: `id` is a page's name, of a-z, 0-9, _ and -, and not index",
    ]);
    assert.deepEqual(problems("- {id: a, title: A, cases: []}\n- {id: a, title: B, cases: []}"), [
      "chapter `a`: the id is another chapter's",
    ]);
    assert.deepEqual(problems("- {id: a, cases: [], colour: red}"), [
      "chapter 1: unknown key `colour` (allowed: id, title, intro, cases)",
      "chapter `a`: `title` is a line of text",
    ]);
    assert.deepEqual(problems("- {id: a, title: A, cases: [{case: levels/l4/abs_split, test: [one_solution]}, 3]}"), [
      "chapter `a`, case 1: unknown key `test` (allowed: case, tests, at)",
      "chapter `a`, case 2: a case is a case's id or {case, tests, at}",
    ]);
    assert.deepEqual(problems("- {id: a, title: A, cases: levels/l4/abs_split}"), ["chapter `a`: `cases` is a list"]);
  });

  it("fails on YAML that can't be read, as YAML 1.2 reads it", () => {
    assert.equal(problems("- {id: a, id: b}").length, 1);
  });
});

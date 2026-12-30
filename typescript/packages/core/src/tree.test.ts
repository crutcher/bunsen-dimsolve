import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { compareStageData } from "./compare.js";
import { Rat } from "./rational.js";
import { type CaseTree, readCase } from "./read.js";
import { type ResultData, type ResultMap, writeYaml } from "./result.js";
import { arbBadDescriptionText, arbBadLabelText, arbCaseTree } from "./testing/arbitraries.js";
import { readStageData, treeData } from "./tree.js";

const FULL = { diagnostics: true, pruning: true, stages: true };

function tree(text: string): CaseTree {
  const r = readCase(text);
  if (!r.ok) throw new Error(r.problems.map((p) => `${p.at} ${p.code}`).join(", "));
  return r.tree;
}

function printed(t: CaseTree): string {
  return writeYaml(treeData(t));
}

describe("treeData", () => {
  it("writes keys in the format's order, entries in the order written, and leaves empty sections out", () => {
    const t = tree(`
invocations: {i: {shapes: {x: [12/8, 2]}, instance: k1}}
instances: {k1: {tile: 4}}
contract:
  yields: {y: [[$mul, b, tile]]}
  accepts: {x: [b, 3]}
  rules: {}
  let: {}
  for_some: {w: {witness: public, domain: int}, b: {ge: 1, domain: int}}
  params: {tile: {domain: int_ge_1}}
`);
    expect(printed(t)).toBe(
      [
        "contract:",
        "  params: {tile: {domain: int_ge_1}}",
        "  for_some: {w: {domain: int, witness: public}, b: {domain: int, ge: 1}}",
        "  accepts: {x: [b, 3]}",
        '  yields: {"y": [[$mul, b, tile]]}',
        "instances: {k1: {tile: 4}}",
        'invocations: {i: {instance: k1, shapes: {x: ["3/2", 2]}}}',
        "",
      ].join("\n"),
    );
  });

  it("keeps a membership as written, an $if's short form, and params: {} and instances: {}", () => {
    const t = tree(`
contract:
  params: {}
  for_some: {h: {domain: int, mod: 4, rem: 0}}
  let:
    s: [$if, [$lt, h, 4], h]
    m: {be: [$mul,  h,   6/4], domain: rat_ne_0, lt: 9}
  requires: {q: {when: [[$gt, h, 0]], domain: int, term: s}}
  accepts: {x: [h]}
instances: {}
`);
    const d = treeData(t);
    expect(d).toMatchObject({
      contract: {
        params: {},
        for_some: { h: { domain: "int", mod: expect.anything(), rem: expect.anything() } },
        let: {
          s: ["$if", ["$lt", "h", Rat.of(4n)], "h"],
          m: { be: ["$mul", "h", Rat.of(3n, 2n)], domain: "rat_ne_0", lt: expect.anything() },
        },
        requires: { q: { term: "s", domain: "int", when: [["$gt", "h", Rat.of(0n)]] } },
      },
      instances: {},
    });
    expect(Object.keys((d.contract as Record<string, object>).requires?.["q" as never] ?? {})).toEqual([
      "term",
      "domain",
      "when",
    ]);
  });

  it("writes each expression as a flow list, however long, numbers reduced", () => {
    const long = `[$add, ${Array.from({ length: 30 }, (_, i) => `x${i}`).join(", ")}, [$ratio, 1, 6/4]]`;
    const t = tree(`contract: {for_some: {h: {domain: int}}, accepts: {x: [h, ${long}]}}`);
    expect(printed(t).split("\n")).toEqual([
      "contract:",
      "  for_some: {h: {domain: int}}",
      "  accepts:",
      "    x:",
      "      - h",
      `      - ${long.replace("6/4", '"3/2"')}`,
      "",
    ]);
  });

  it("writes an instance with problems of its own as written, so that reading the tree finds them again", () => {
    const text = `
contract: {params: {k: {domain: int}}, for_some: {}, accepts: {a: [k]}}
instances: {ok: {k: "6/4"}, word: {k: two, j: "6/4"}, huge: {k: "9007199254740992"}, flat: ~}
`;
    const t = tree(text);
    expect(printed(t).split("\n").slice(-2)).toEqual([
      'instances: {ok: {k: "3/2"}, word: {k: two, j: "6/4"}, huge: {k: "9007199254740992"}, flat: null}',
      "",
    ]);
    expect(tree(printed(t))).toEqual(t);
  });

  it("gives a stage file with read's problems for an invalid case", () => {
    expect(readStageData(readCase("contract: {for_some: {h: {domain: 5}}}"))).toEqual({
      outcome: "invalid",
      problems: [
        { at: "accepts", code: "missing_key" },
        { at: "for_some.h.domain", code: "wrong_kind" },
      ],
    });
  });

  it("reads a printed tree back as the same tree", async () => {
    await fc.assert(
      fc.property(arbCaseTree, (loose) => {
        const first = readCase(printed(loose));
        expect(first.ok).toBe(true);
        if (!first.ok) return;
        const again = readCase(printed(first.tree));
        expect(again.ok && again.tree).toEqual(first.tree);
        // An instance written with problems is read with them.
        const ok = (t: CaseTree) => t.instances?.map((i) => i.value.ok);
        expect(ok(first.tree)).toEqual(ok(loose));
      }),
    );
  });

  it("is idempotent: printing a printed tree, read, gives the same text", async () => {
    await fc.assert(
      fc.property(arbCaseTree, (loose) => {
        const text = printed(loose);
        const r = readCase(text);
        expect(r.ok && printed(r.tree)).toBe(text);
        if (r.ok) expect(compareStageData(treeData(loose), treeData(r.tree), FULL)).toEqual([]);
      }),
    );
  });

  it("writes a contract's name, label and description first, a description over lines as a literal block", () => {
    const t = tree(`
contract:
  for_some: {pad: {domain: int}}
  accepts: {t: [pad]}
  description: "The yielded dim, \u2265 1.\\n\\n  One past the accepted one.\\n"
  label: "Padding: one past"
  name: pad
`);
    expect(printed(t)).toBe(
      [
        "contract:",
        "  name: pad",
        '  label: "Padding: one past"',
        "  description: |",
        "    The yielded dim, \u2265 1.",
        "",
        "      One past the accepted one.",
        "  for_some: {pad: {domain: int}}",
        "  accepts: {t: [pad]}",
        "",
      ].join("\n"),
    );
    expect(tree(printed(t))).toEqual(t);
  });

  it("quotes a description that a literal block would not read back as the same, and keeps each one's line feeds", () => {
    const shown = (d: string) => {
      const t = tree(`contract: {description: ${JSON.stringify(d)}, for_some: {}, accepts: {t: [1]}}`);
      expect(tree(printed(t)).contract.description?.value.text).toBe(d);
      return writeYaml({ description: d }).split("\n").slice(0, -1);
    };
    expect(shown("  leading space\nx")).toEqual(['description: "  leading space\\nx"']);
    expect(shown("\n\n")).toEqual(['description: "\\n\\n"']);
    expect(shown("one line")).toEqual(['description: "one line"']);
    expect(shown("a\u2028b\nc")).toEqual(['description: "a\\u2028b\\nc"']);
    expect(shown("a\nb")).toEqual(["description: |-", "  a", "  b"]);
    expect(shown("\na\n\n\n")).toEqual(["description: |+", "", "  a", "", ""]);
  });

  it("finds a fault written in a name or a text position as read's one problem, at its path", async () => {
    const faults: fc.Arbitrary<[string, ResultData, string]> = fc.oneof(
      fc.constantFrom<[string, ResultData, string]>(
        ["name", "Pad", "syntax"],
        ["name", "off", "reserved_name"],
        ["name", true, "reserved_name"],
        ["name", Rat.of(3n), "syntax"],
        ["label", Rat.of(3n), "wrong_kind"],
        ["label", [], "wrong_kind"],
        ["description", false, "wrong_kind"],
        ["description", {}, "wrong_kind"],
      ),
      arbBadLabelText.map((t): [string, ResultData, string] => ["label", t, "text_form"]),
      arbBadDescriptionText.map((t): [string, ResultData, string] => ["description", t, "text_form"]),
    );
    await fc.assert(
      fc.property(arbCaseTree, faults, (t, [key, value, code]) => {
        const d = treeData(t);
        const contract: ResultMap = { ...(d.contract as ResultMap), [key]: value };
        const r = readCase(writeYaml({ ...d, contract }));
        expect(r.ok ? [] : r.problems.map((p) => [p.at, p.code])).toEqual([[key, code]]);
      }),
    );
  });
});

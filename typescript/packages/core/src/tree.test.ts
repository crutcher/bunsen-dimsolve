import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { compareStageData } from "./compare.js";
import { Rat } from "./rational.js";
import { type CaseTree, readCase } from "./read.js";
import { writeYaml } from "./result.js";
import { arbCaseTree } from "./testing/arbitraries.js";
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
});

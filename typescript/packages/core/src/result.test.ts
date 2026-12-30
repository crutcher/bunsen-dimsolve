import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { compareResults, compareStageData, keyedByName, yamlToData } from "./compare.js";
import { Rat } from "./rational.js";
import { readCase } from "./read.js";
import { type ResultData, type ResultMap, runCase, runRead, Written, writeYaml } from "./result.js";
import { arbCaseText, arbDescriptionText, arbL1CaseText, arbLabelText, arbRat } from "./testing/arbitraries.js";
import { isYamlFailure, readYaml } from "./yaml.js";

const FULL = { diagnostics: true, pruning: true, stages: false };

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
    fc.constantFrom("valid", "accepts.x[1]", "[$lt, k, 0]", "$values.pad", "$case", "on", "n", "a: b", "#c"),
    fc.boolean(),
    fc.array(tie("d"), { maxLength: 4 }),
    fc.dictionary(fc.constantFrom("at", "y", "n", "value", "x_note", "outcome"), tie("d"), { maxKeys: 4 }),
  ),
})).d;

describe("writeYaml", () => {
  it("writes YAML that reads back as the same data", async () => {
    await fc.assert(
      fc.property(fc.dictionary(fc.constantFrom("a", "b", "on", "y"), arbData, { maxKeys: 4 }), (d) => {
        expect(compareResults(roundTrip(d), d, FULL)).toEqual([]);
      }),
    );
  });

  it("writes a value kept as written with each scalar of its kind, a quoted number quoted", () => {
    const y = readYaml('{k: two, "7": "4", 8: 0x10, t: "9007199254740992", f: 1.5, n: ~, b: true, s: [1, "1/2"]}');
    if (isYamlFailure(y)) throw new Error(y.message);
    expect(writeYaml({ i: new Written(y) })).toBe(
      'i: {k: two, "7": "4", 8: 16, t: "9007199254740992", f: 1.5, "n": null, b: true, s: [1, "1/2"]}\n',
    );
    expect(compareResults(roundTrip({ i: new Written(y) }), { i: new Written(y) }, FULL)).toEqual([]);
  });

  it("writes any string, over lines or not, as YAML that reads back as the same string, in block and in flow style", async () => {
    const arbText = fc.oneof(
      fc.string({ unit: "binary" }),
      fc.string({ unit: "binary-ascii" }),
      arbLabelText,
      arbDescriptionText,
      fc
        .array(fc.constantFrom("a", " ", "\n", "\r", "\t", "#", ":", "\u0085", "\u2028", "\ufeff", "é"))
        .map((cs) => cs.join("")),
    );
    await fc.assert(
      fc.property(arbText, (t) => {
        for (const d of [{ a: t }, { a: { b: [t] } }, { a: [{ b: t, c: "x" }] }, { a: [t] }]) {
          const text = writeYaml(d);
          const y = readYaml(text);
          if (isYamlFailure(y)) throw new Error(`${y.message}: ${JSON.stringify(text)}`);
          // Compared as strings, never as the numbers some strings spell: a number reads as a Rat, never a string.
          expect(yamlToData(y)).toStrictEqual(d);
        }
      }),
      { numRuns: 300 },
    );
  });

  it("writes a string over lines as a value in block style as a literal block, never folded into flow style", () => {
    expect(writeYaml({ d: { label: "x", description: "a\n\nb\n" } })).toBe(
      "d:\n  label: x\n  description: |\n    a\n\n    b\n",
    );
    expect(writeYaml({ d: ["a\nb"] })).toBe("d:\n  - |-\n    a\n    b\n");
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

  it("skips x_ keys only in maps whose keys the format fixes, never in maps keyed by names", () => {
    const named = {
      signature: { params: { x_p: { domain: "int" } } },
      instances: { x_i: { outcome: "instantiated" } },
      invocations: {
        x_c: { outcome: "accepted", witness: { x_w: "1" }, shapes: { x_s: ["2"] } },
        r: { outcome: "rejected", failures: [], forced: { x_f: "3" }, inadmissible: [] },
      },
    };
    const none = {
      signature: { params: {} },
      instances: {},
      invocations: {
        x_c: { outcome: "accepted", witness: {}, shapes: {} },
        r: { outcome: "rejected", failures: [], forced: {}, inadmissible: [] },
      },
    };
    expect(compareResults(named, none, FULL).map((d) => d.at)).toEqual([
      "instances.x_i",
      "invocations.r.forced.x_f",
      "invocations.x_c.shapes.x_s",
      "invocations.x_c.witness.x_w",
      "signature.params.x_p",
    ]);
    const own = { instances: { i: { outcome: "instantiated", x_note: "a" } }, signature: { params: { p: {} } } };
    const plain = { instances: { i: { outcome: "instantiated" } }, signature: { params: { p: { x_why: "b" } } } };
    expect(compareResults(own, plain, FULL)).toEqual([]);
  });

  it("names the maps keyed by names", () => {
    expect(keyedByName(["invocations"])).toBe(true);
    expect(keyedByName(["invocations", "c", "forced"])).toBe(true);
    expect(keyedByName(["invocations", "c"])).toBe(false);
    expect(keyedByName(["invocations", "c", "failures", "[0]"])).toBe(false);
    expect(keyedByName(["signature"])).toBe(false);
    expect(keyedByName([])).toBe(false);
  });

  it("skips what isn't guaranteed", () => {
    const expected = { problems: [{ at: "x", code: "syntax" }], template: { call: [{ at: "y", pruned: true }] } };
    const actual = { problems: [], template: { call: [{ at: "y" }] } };
    expect(compareResults(expected, actual, FULL).map((d) => d.at)).toEqual(["problems", "template.call.[0].pruned"]);
    expect(compareResults(expected, actual, { diagnostics: false, pruning: false, stages: false })).toEqual([]);
  });

  it("compares an instance's class strictly, and its report only under diagnostics, a vacuous refusal's at never", () => {
    const none = { diagnostics: false, pruning: false, stages: false };
    const expected = {
      instances: { i: { outcome: "invalid", problems: [{ at: "$case.instances.i", code: "bound" }] } },
    };
    const actual = { instances: { i: { outcome: "invalid", problems: [] } } };
    expect(compareResults(expected, actual, FULL).map((d) => d.at)).toEqual(["instances.i.problems"]);
    expect(compareResults(expected, actual, none)).toEqual([]);
    expect(compareResults(expected, { instances: { i: { outcome: "refused" } } }, none).map((d) => d.at)).toEqual([
      "instances.i.outcome",
    ]);
    const vacuous = { instances: { i: { outcome: "refused", check: "vacuous", at: "rules.r.$eq[0]" } } };
    expect(compareResults(vacuous, { instances: { i: { outcome: "refused", check: "vacuous" } } }, FULL)).toEqual([]);
    const membership = { instances: { i: { outcome: "refused", check: "membership", at: "$values.k", value: "0" } } };
    expect(compareResults(vacuous, membership, FULL).map((d) => d.at)).toEqual([
      "instances.i.check",
      "instances.i.value",
    ]);
    expect(compareResults(vacuous, membership, none)).toEqual([]);
  });

  it("compares the determination's cases only under stages", () => {
    const expected = { determination: { outcome: "solvable", cases: [{ bindings: [], checks: ["x[0]"] }] } };
    const actual = { determination: { outcome: "solvable", cases: [{ bindings: [], checks: [] }] } };
    expect(compareResults(expected, actual, { ...FULL, stages: true }).map((d) => d.at)).toEqual([
      "determination.cases.[0].checks",
    ]);
    expect(compareResults(expected, actual, FULL)).toEqual([]);
  });
});

describe("compareStageData", () => {
  const g = { diagnostics: true, pruning: true, stages: true };

  it("compares the order of a map's keys, and skips no x_ key", () => {
    const expected = { contract: { for_some: { b: {}, x_win: { domain: "int" } } } };
    expect(compareStageData(expected, { contract: { for_some: { x_win: { domain: "int" }, b: {} } } }, g)).toEqual([
      {
        at: "contract.for_some (key order)",
        path: ["contract", "for_some"],
        keyOrder: true,
        expected: "b, x_win",
        actual: "x_win, b",
      },
    ]);
    expect(
      compareStageData(expected, { contract: { for_some: { b: {}, x_win: { domain: "rat" } } } }, g).map((d) => d.at),
    ).toEqual(["contract.for_some.x_win.domain"]);
  });

  it("compares numbers by value, and skips an invalid stage's problems only without diagnostics", () => {
    expect(
      compareStageData({ le: "9007199254740993", n: "6/4" }, { le: Rat.of(2n ** 53n + 1n), n: Rat.of(3n, 2n) }, g),
    ).toEqual([]);
    const expected = { outcome: "invalid", problems: [{ at: "x", code: "syntax" }] };
    const actual = { outcome: "invalid", problems: [] };
    expect(compareStageData(expected, actual, g)).toHaveLength(1);
    expect(compareStageData(expected, actual, { ...g, diagnostics: false })).toEqual([]);
  });
});

describe("runCase", () => {
  it("gives the same result with a contract's name, label and description as without: they have no meaning for a solve", async () => {
    const arbHead = fc.record(
      { name: fc.constantFrom("pad", "h", "p", "s0"), label: arbLabelText, description: arbDescriptionText },
      { requiredKeys: [] },
    );
    await fc.assert(
      fc.property(arbCaseText, arbHead, (text, head) => {
        expect(text.startsWith("contract:\n")).toBe(true);
        const lines = Object.keys(head).length === 0 ? "" : writeYaml(head).replace(/^(?=.)/gm, "  ");
        const withHead = `contract:\n${lines}${text.slice("contract:\n".length)}`;
        const profile = { level: "L1", extensions: [] } as const;
        expect(runCase(withHead, profile)).toStrictEqual(runCase(text, profile));
      }),
    );
  });

  it("leaves invocations out of the result of a case with none", () => {
    const contract = "contract: {for_some: {b: {domain: int, ge: 1}}, accepts: {x: [b, [$mul, b, 2]]}}";
    for (const text of [contract, `${contract}\ninvocations: {}`]) {
      const r = runCase(text, { level: "L0", extensions: [] });
      expect(r.outcome).toBe("valid");
      expect(Object.keys(r)).not.toContain("invocations");
    }
  });

  it("refuses a case whose rule over constants alone doesn't hold, so no invocation runs", () => {
    const text =
      "contract: {for_some: {c: {domain: int}}, rules: {fails: [$eq, 1, 2]}, accepts: {a: [c]}}\ninvocations: {two: {shapes: {a: [2]}}}";
    expect(runCase(text, { level: "L0", extensions: [] })).toEqual({
      profile: { level: "L0", extensions: [] },
      outcome: "invalid",
      problems: [{ at: "rules.fails", code: "never_holds" }],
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
        "determination:",
        "  outcome: solvable",
        '  cases: [{bindings: [{unknown: b, at: "accepts.x[0]", round: 0}], checks: []}]',
        "template: {implied: [], determinacy: [], call: []}",
        "invocations: {i: {outcome: rejected, failures: [{check: membership, at: for_some.b, value: 1}]}}",
        "",
      ].join("\n"),
    );
  });
});

describe("an instance with problems of its own", () => {
  const text = `
contract:
  params: {k: {domain: int}, tile: {domain: int, ge: 1}}
  for_some: {h: {domain: int}}
  accepts: {a: [[$mul, h, tile], [$add, h, k]]}
instances:
  ok: {k: 2, tile: 4}
  word: {k: two, tile: 4}
  zero: {k: 2, tile: 0}
invocations:
  fits: {instance: ok, shapes: {a: [12, 5]}}
  lost: {instance: word, shapes: {a: [12, 5]}}
  low: {instance: zero, shapes: {a: [12, 5]}}
`;

  it("is invalid, the case stays valid, and no invocation of an instance not instantiated runs", () => {
    const r = runCase(text, { level: "L1", extensions: [] });
    expect(r.outcome).toBe("valid");
    expect(r.instances).toEqual({
      ok: { outcome: "instantiated" },
      word: { outcome: "invalid", problems: [{ at: "$case.instances.word.k", code: "not_a_number" }] },
      zero: { outcome: "refused", check: "membership", at: "$values.tile", value: Rat.ZERO },
    });
    const invocations = r.invocations as ResultMap;
    expect(Object.values(invocations).map((o) => (o as ResultMap).outcome)).toEqual(["accepted", "not_run", "not_run"]);
  });

  it("leaves the case's own problems the case's, with none of an instance's", () => {
    const r = runCase(text.replace("for_some: {h: {domain: int}}", "for_some: {h: {domain: integer}}"), {
      level: "L1",
      extensions: [],
    });
    expect(r).toMatchObject({ outcome: "invalid", problems: [{ at: "for_some.h.domain", code: "membership_form" }] });
  });

  /** A case's text with its instance i's line, and the entries written in it. */
  const withInstance = arbCaseText
    .map((t) => ({ text: t, entries: /^instances: \{i: \{(.*)\}\}$/m.exec(t)?.[1] }))
    .filter((c): c is { text: string; entries: string } => c.entries !== undefined);

  it("is invalid with its own problems alone, and leaves the rest of the result as it was", async () => {
    await fc.assert(
      fc.property(withInstance, fc.nat({ max: 2 }), ({ text: t, entries }, kind) => {
        const first = entries.split(":")[0] ?? "";
        const [bad, problems] =
          kind === 0 && entries !== ""
            ? [`${first}: two`, [{ at: `$case.instances.bad.${first}`, code: "not_a_number" }]]
            : kind === 1 && entries !== ""
              ? ["", [{ at: "$case.instances.bad", code: "given_mismatch" }]]
              : [
                  [entries, "zz: 1"].filter((e) => e !== "").join(", "),
                  [{ at: "$case.instances.bad.zz", code: "given_mismatch" }],
                ];
        const L0 = { level: "L0", extensions: [] } as const;
        const before = runCase(t, L0);
        const after = runCase(
          t.replace(/^instances: \{i: \{.*\}\}$/m, `instances: {i: {${entries}}, bad: {${bad}}}`),
          L0,
        );
        if (before.outcome !== "valid") {
          expect(after).toEqual(before);
          return;
        }
        expect((after.instances as ResultMap).bad).toEqual({ outcome: "invalid", problems });
        const { bad: _, ...rest } = after.instances as ResultMap;
        expect(compareResults(before, { ...after, instances: rest }, { ...FULL, stages: true })).toEqual([]);
      }),
      { numRuns: 300 },
    );
  });
});

describe("a result at L1", () => {
  it("gives every contract L0 solves the same outcomes, reports and cases as L0", async () => {
    const L0 = { level: "L0", extensions: [] } as const;
    const L1 = { level: "L1", extensions: [] } as const;
    const ALL = { diagnostics: true, pruning: true, stages: true };
    await fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText), (text) => {
        const at0 = runCase(text, L0);
        const solvable = (r: ResultMap) => (r.determination as ResultMap | undefined)?.outcome === "solvable";
        if (!solvable(at0)) return;
        const at1 = runCase(text, L1);
        expect(compareResults({ ...at0, profile: "" }, { ...at1, profile: "" }, ALL)).toEqual([]);
      }),
      { numRuns: 300, seed: 19 },
    );
  });
});

describe("runCase at L2", () => {
  it("writes each block in the determination's cases, and each block condition in the template", () => {
    const text = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: rat}, w: {domain: rat}}
  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}
instances: {i: {k: 2}}
`;
    const r = runCase(text, { level: "L2", extensions: [] });
    expect(r.determination).toEqual({
      outcome: "solvable",
      cases: [
        {
          bindings: [],
          blocks: [{ block: ["accepts.a[0]", "accepts.a[1]"], unknowns: ["h", "w"], round: Rat.ONE }],
          checks: [],
        },
      ],
    });
    expect(r.template).toEqual({
      implied: [],
      determinacy: [{ block: ["accepts.a[0]", "accepts.a[1]"], variables: ["h", "w"] }],
      call: [],
    });
  });
});

describe("runCase at L3", () => {
  it("writes a quotient or a remainder as its division's path, and names only variables in the witness", () => {
    const text = `
contract:
  for_some: {h: {domain: int}}
  accepts: {a: [[$add, [$div, h, 4], [$mul, 2, h]], [$mod, h, 4]]}
invocations:
  c: {shapes: {a: [11, 1]}}
`;
    const r = runCase(text, { level: "L3", extensions: [] });
    expect(r.determination).toEqual({
      outcome: "solvable",
      cases: [
        {
          bindings: [{ unknown: { remainder: "accepts.a[0].$add[0]" }, at: "accepts.a[1]", round: Rat.ONE }],
          blocks: [
            {
              block: ["accepts.a[0]", "accepts.a[0].$add[0].$div[0]"],
              unknowns: ["h", { quotient: "accepts.a[0].$add[0]" }],
              round: Rat.of(2n),
            },
          ],
          checks: [],
        },
      ],
    });
    expect(r.invocations).toMatchObject({ c: { outcome: "accepted", witness: { h: Rat.of(5n) } } });
  });
});

describe("runCase at L4", () => {
  it("writes each case's guards as its when, and a block condition's when, once for each when", () => {
    const text = `
contract:
  params: {d: {domain: int}}
  for_some: {n: {domain: int, le: 4}, h: {domain: rat}, w: {domain: rat}}
  accepts: {m: [[$abs, [$sub, n, 4]]], a: [[$if, [$gt, n, 1], [$add, h, [$mul, d, w]], [$add, h, w]], [$sub, h, w]]}
instances: {i: {d: 2}}
invocations:
  fits: {instance: i, shapes: {m: [2], a: [4, 2]}}
  low: {instance: i, shapes: {m: [9], a: [4, 2]}}
`;
    const r = runCase(text, { level: "L4", extensions: [] });
    // The if at a[0] comes first in path order: its block binds h and w, and then the abs binds n.
    const gt = ["$gt", "n", Rat.ONE];
    const sub = ["$sub", "n", Rat.of(4n)];
    const when = (r.determination as { cases: { when: unknown }[] }).cases.map((c) => c.when);
    expect(when).toEqual([
      [gt, ["$ge", sub, Rat.ZERO]],
      [gt, ["$lt", sub, Rat.ZERO]],
      [
        ["$le", "n", Rat.ONE],
        ["$ge", sub, Rat.ZERO],
      ],
      [
        ["$le", "n", Rat.ONE],
        ["$lt", sub, Rat.ZERO],
      ],
    ]);
    // The block condition where n > 1, once, though both cases below that split hold it.
    expect(r.template).toEqual({
      implied: [],
      determinacy: [{ block: ["accepts.a[0]", "accepts.a[1]"], variables: ["h", "w"], when: [gt] }],
      call: [],
    });
    // n = 6 fails le 4, and n = 2 holds, where h + 2w = 4.
    expect(r.invocations).toMatchObject({ fits: { outcome: "accepted", witness: { n: Rat.of(2n) } } });
    // n = 13 fails le 4, and n = -5 holds, where h + w = 4.
    expect(r.invocations).toMatchObject({
      low: { outcome: "accepted", witness: { h: Rat.of(3n), n: Rat.of(-5n), w: Rat.ONE } },
    });
  });

  it("writes no when for a case with no guards: a term with one piece left is not split", () => {
    // conformance/levels/l4/one_piece/: the if over 2 > 1 is its then piece, and t's condition has no when either.
    const text = `
contract:
  params: {t: {domain: int}}
  for_some: {w: {domain: int}}
  accepts: {x: [[$if, [$gt, 2, 1], [$mul, t, w], w]]}
instances: {three: {t: 3}, zero: {t: 0}}
invocations:
  one: {instance: three, shapes: {x: [6]}}
`;
    const r = runCase(text, { level: "L4", extensions: [] });
    expect(r.determination).toEqual({
      outcome: "solvable",
      cases: [{ bindings: [{ unknown: "w", at: "accepts.x[0]", round: Rat.ONE }], checks: [] }],
    });
    expect(r.template).toMatchObject({
      determinacy: [{ at: "accepts.x[0].$if[1].$mul[0]", membership: { domain: "rat", ne: Rat.ZERO } }],
    });
    expect(r.instances).toEqual({ three: { outcome: "instantiated" }, zero: { outcome: "unsolvable", free: ["w"] } });
    expect(r.invocations).toEqual({
      one: { outcome: "accepted", witness: { w: Rat.of(2n) }, shapes: { x: [Rat.of(6n)] } },
    });
  });

  it("decides a zero quotient over a numerator read at the call there, not at instantiate", () => {
    // conformance/levels/l1/vacuous_numerator/: (n - 6) / h = 0 holds for every h where n = 6.
    const text = `
contract:
  params: {u: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat, witness: public}}
  accepts: {m: [n]}
  rules: {r: [$eq, [$ratio, [$sub, n, 6], h], u]}
instances: {zero: {u: 0}}
invocations:
  six: {instance: zero, shapes: {m: [6]}}
  seven: {instance: zero, shapes: {m: [7]}}
`;
    const r = runCase(text, { level: "L1", extensions: [] });
    expect(r.instances).toEqual({ zero: { outcome: "instantiated" } });
    const zero = (at: string) => ({ check: "membership", at, value: Rat.ZERO });
    expect(r.invocations).toEqual({
      six: { outcome: "rejected", failures: [zero("rules.r.$eq[0]"), zero("rules.r.$eq[0].$ratio[0]")] },
      seven: { outcome: "rejected", failures: [zero("rules.r.$eq[0]")] },
    });
  });

  it("writes forced and inadmissible with a cases failure, and only then", () => {
    const text = `
contract:
  for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 10}}
  accepts: {x: [h, [$abs, [$sub, w, 4]]]}
invocations:
  none: {shapes: {x: [2, 3]}}
  one: {shapes: {x: [2, 7]}}
`;
    const r = runCase(text, { level: "L4", extensions: [] });
    expect(r.invocations).toEqual({
      none: {
        outcome: "rejected",
        failures: [{ check: "cases", at: "accepts.x[1]" }],
        forced: { h: Rat.of(2n) },
        inadmissible: ["w"],
      },
      one: { outcome: "accepted", witness: { h: Rat.of(2n), w: Rat.of(11n) }, shapes: { x: [Rat.of(2n), Rat.of(7n)] } },
    });
    expect(writeYaml({ i: r.invocations as ResultMap })).toContain("forced: {h: 2}");
  });
});

describe("runRead", () => {
  it("gives what runCase gives, from what read gave", async () => {
    await fc.assert(
      fc.property(arbCaseText, (text) => {
        const l1 = { level: "L1", extensions: [] } as const;
        expect(runRead(readCase(text), l1)).toEqual(runCase(text, l1));
      }),
      { numRuns: 100 },
    );
  });
});

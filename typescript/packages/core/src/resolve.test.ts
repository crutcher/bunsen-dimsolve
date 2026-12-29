import { describe, expect, it } from "vitest";
import { Rat } from "./rational.js";
import { readCase } from "./read.js";
import { type ResolvedCase, resolveCase } from "./resolve.js";
import { printTerm } from "./system.js";
import { resolveStageData } from "./systemfile.js";

function resolve(text: string): ReturnType<typeof resolveCase> {
  const r = readCase(text);
  if (!r.ok) throw new Error(`read: ${r.problems.map((p) => `${p.at} ${p.code}`).join(", ")}`);
  return resolveCase(r.tree);
}

function problems(text: string): string[] {
  const r = resolve(text);
  return r.ok ? [] : r.problems.map((p) => `${p.at} ${p.code}`);
}

function resolved(text: string): ResolvedCase {
  const r = resolve(text);
  if (!r.ok) throw new Error(r.problems.map((p) => `${p.at} ${p.code}`).join(", "));
  return r.resolved;
}

describe("resolveCase", () => {
  it("leaves a contract's name, label and description out of the system, a name shared with a variable too", () => {
    const body = "for_some: {pad: {domain: int}}, accepts: {t: [pad]}, yields: {u: [[$add, pad, 1]]}";
    const described = `contract: {name: pad, label: "Padding", description: "One past.\\n\\nAt least 1.", ${body}}`;
    expect(resolveStageData(resolve(described))).toStrictEqual(resolveStageData(resolve(`contract: {${body}}`)));
  });

  it("reports names: duplicates, unknown, let order, relation positions", () => {
    const text = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}, k: {domain: int}}
  let: {early: [$add, late, 1], late: [$mul, h, 2]}
  rules: {loud: [$add, h, 1]}
  accepts: {a: [h, [$add, q, 1], [$mul, 2, [$lt, h, 3]], [$if, h, 1, 2]]}
instances: {i: {k: 1}}
`;
    expect(problems(text)).toEqual([
      "accepts.a[1].$add[0] unknown_name",
      "accepts.a[2].$mul[1] relation_position",
      "accepts.a[3].$if[0] relation_position",
      "for_some.k duplicate_name",
      "let.early.$add[0] let_order",
      "rules.loud relation_position",
    ]);
  });

  it("reports membership forms at the key at fault", () => {
    const text = `
contract:
  params:
    p: {domain: real, mod: 2}
    q: {domain: rat, mod: 2}
    r: {domain: int, gt: 0, ge: 1}
    s: {domain: int, rem: 1}
    t: {domain: int, mod: 4, rem: 4}
    u: {domain: int_ge_1, ge: 2}
    v: {domain: int, witness: internal}
    w: {domain: int, ne: [3]}
    x: {domain: int, ne: [3, 2]}
    y: {domain: int, ne: [2, 2]}
    z: {domain: int_ne_0, ne: [1, 2]}
  for_some: {h: {domain: int}, g: {domain: int, witness: hidden}}
  accepts: {a: [h, g]}
instances: {i: {p: 1, q: 1, r: 1, s: 1, t: 1, u: 2, v: 1, w: 1, x: 1, y: 1, z: 3}}
`;
    expect(problems(text)).toEqual([
      "for_some.g.witness membership_form",
      "params.p.domain membership_form",
      "params.q.mod membership_form",
      "params.r.gt membership_form",
      "params.s.rem membership_form",
      "params.t.rem membership_form",
      "params.u.ge membership_form",
      "params.v.witness membership_form",
      "params.w.ne membership_form",
      "params.x.ne membership_form",
      "params.y.ne membership_form",
      "params.z.ne membership_form",
    ]);
  });

  it("makes an ne list of two or more increasing numbers a membership that excludes each", () => {
    const r = resolved(
      "contract: {for_some: {h: {domain: int, ne: [-1, 3/2, 2]}, g: {domain: rat, ne: 5}}, accepts: {a: [h, g]}}",
    );
    const ms = r.system.variables.map((v) => v.membership.data());
    expect(ms.map((m) => m.ne)).toEqual([[Rat.of(-1n), Rat.of(3n, 2n), Rat.of(2n)], Rat.of(5n)]);
  });

  it("makes a variable named in a dim public by default, and any other internal, unless its witness says", () => {
    const text = `
contract:
  for_some:
    a: {domain: int}
    b: {domain: int}
    c: {domain: int}
    d: {domain: int}
    e: {domain: int, witness: public}
    f: {domain: int, witness: internal}
    g: {domain: int}
  let: {s: [$mul, c, 2]}
  rules: {r: [$eq, d, a]}
  accepts: {x: [[$add, [$abs, a], 1], s, e, f]}
  yields: {y: [[$if, [$lt, b, 0], 1, 2]]}
`;
    const witness = Object.fromEntries(resolved(text).system.variables.map((v) => [v.name, v.witness]));
    expect(witness).toEqual({
      a: "public",
      b: "public",
      c: "internal",
      d: "internal",
      e: "public",
      f: "internal",
      g: "internal",
    });
  });

  it("checks rem only to be an integer against a mod that is itself wrong", () => {
    const text = `
contract:
  for_some:
    a: {domain: int, mod: 3/2, rem: 5}
    b: {domain: int, mod: 0, rem: -1}
    c: {domain: int, mod: 0, rem: 1/2}
    d: {domain: int, mod: 2, rem: 3}
    e: {domain: int, mod: 2, rem: -1}
  accepts: {x: [a, b, c, d, e]}
`;
    expect(problems(text)).toEqual([
      "for_some.a.mod membership_form",
      "for_some.b.mod membership_form",
      "for_some.c.mod membership_form",
      "for_some.c.rem membership_form",
      "for_some.d.rem membership_form",
      "for_some.e.rem membership_form",
    ]);
  });

  it("needs instances for params: {}, a contract with parameters", () => {
    expect(
      problems(
        "contract: {params: {}, for_some: {a: {domain: int}}, accepts: {x: [a]}}\ninvocations: {one: {shapes: {x: [3]}}}",
      ),
    ).toEqual(["$case.instances given_mismatch"]);
  });

  it("reports an invocation's given values that don't match the contract as the case's", () => {
    const text = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}}
  accepts: {a: [h, [$add, h, k]]}
  yields: {y: [[$mul, 2, h]]}
instances: {short: {}, extra: {k: 1, j: 2}}
invocations:
  lost: {instance: missing, shapes: {a: [1, 2]}}
  yielded: {instance: extra, shapes: {a: [1, 2], y: [2]}}
  narrow: {instance: extra, shapes: {a: [1]}}
  stray: {instance: extra, shapes: {a: [1, 2], b: [3]}}
  bare: {shapes: {a: [1, 2]}}
`;
    expect(problems(text)).toEqual([
      "$case.invocations.bare given_mismatch",
      "$case.invocations.lost.instance unknown_name",
      "$case.invocations.narrow.shapes.a given_mismatch",
      "$case.invocations.stray.shapes.b unknown_name",
      "$case.invocations.yielded.shapes.y given_mismatch",
    ]);
  });

  it("keeps an instance's own problems, read's and its own, as that instance's, and the case valid", () => {
    const r = resolved(`
contract:
  params: {k: {domain: int}, tile: {domain: int, ge: 1}}
  for_some: {h: {domain: int}}
  accepts: {a: [[$mul, h, tile], [$add, h, k]]}
instances:
  ok: {k: 2, tile: 4}
  short: {k: 2}
  extra: {k: 2, tile: 4, j: 1}
  both: {k: 2, tlie: 4}
  word: {k: two, tlie: 4}
  huge: {k: 2, tile: "9007199254740992"}
  flat: 3
invocations:
  lost: {instance: short, shapes: {a: [1, 2]}}
`);
    const shown = r.instances?.map((i) =>
      i.kind === "values"
        ? `${i.name} ${[...i.values.keys()]}`
        : `${i.name}: ${i.problems.map((p) => `${p.at} ${p.code}`).join(", ")}`,
    );
    expect(shown).toEqual([
      "ok k,tile",
      "short: $case.instances.short given_mismatch",
      "extra: $case.instances.extra.j given_mismatch",
      "both: $case.instances.both given_mismatch, $case.instances.both.tlie given_mismatch",
      // Read's problems leave the instance unresolved: its unknown name is not reported too.
      "word: $case.instances.word.k not_a_number",
      "huge: $case.instances.huge.tile bound",
      "flat: $case.instances.flat wrong_kind",
    ]);
  });

  it("refuses a constant operand outside its membership, where its guards hold", () => {
    const text = `
contract:
  for_some: {h: {domain: rat}}
  let: {none: [$sub, 3, 3], bad: {be: [$sub, 1, 2], domain: int_ge_1}}
  accepts: {a: [[$ratio, h, [$sub, 2, 2]], [$ratio, h, none], [$add, h, [$if, [$lt, 1, 0], [$ratio, 1, 0], 2]]]}
  yields: {y: [0, [$ratio, 1, 0]]}
`;
    expect(problems(text)).toEqual([
      "accepts.a[0].$ratio[1] operand_domain",
      "accepts.a[1].$ratio[1] operand_domain",
      "let.bad operand_domain",
      "yields.y[0] operand_domain",
      "yields.y[1].$ratio[1] operand_domain",
    ]);
  });

  it("sorts requirements by binding time, with their guards", () => {
    const r = resolved(`
contract:
  params: {t: {domain: rat}, k: {domain: rat}}
  for_some: {n: {domain: int}}
  let:
    half: {be: [$ratio, n, 2], domain: int}
    step: [$ratio, 1, t]
    safe: [$if, [$gt, t, 0], [$ratio, 1, t], 0]
    fixed: [$if, [$gt, t, 0], [$ratio, 1, 2], 0]
  accepts: {x: [n]}
  yields: {y: [n, step, [$if, [$lt, k, 0], [$ratio, 1, t], [$pow, t, k]]]}
instances: {i: {t: 1, k: 1}}
`);
    const show = (list: typeof r.system.implied) =>
      list.map((q) => [q.at, q.guards.map((g) => `${g.rel} ${printTerm(g.lhs)} ${printTerm(g.rhs)}`).join(", ")]);
    expect(show(r.system.implied)).toEqual([
      ["let.safe.$if[1].$ratio[1]", "$gt t 0"],
      ["let.step.$ratio[1]", ""],
      ["yields.y[1]", ""],
      ["yields.y[2]", ""],
      ["yields.y[2].$if[1].$ratio[1]", "$lt k 0"],
      ["yields.y[2].$if[2].$pow[0]", "$ge k 0, $lt k 0"],
      ["yields.y[2].$if[2].$pow[1]", "$ge k 0"],
    ]);
    expect(show(r.system.call)).toEqual([
      ["let.half", ""],
      ["yields.y[0]", ""],
    ]);
  });

  it("gives no requirement for a constant operand in its membership, at any binding time", () => {
    const r = resolved(`
contract:
  params: {p: {domain: int}}
  for_some: {h: {domain: int}}
  accepts: {x: [h, [$if, [$gt, h, 0], [$ratio, 4, 2], 1], [$if, [$gt, p, 0], [$ratio, 4, 2], 1], [$if, [$gt, h, 0], [$ratio, 1, 0], 1]]}
instances: {i: {p: 1}}
`);
    expect(r.system.implied).toEqual([]);
    expect(r.system.call.map((q) => q.at)).toEqual(["accepts.x[3].$if[1].$ratio[1]"]);
  });

  it("refuses a rule or a declared requirement over constants alone that doesn't hold: never_holds", () => {
    const text = `
contract:
  for_some: {c: {domain: int}}
  let: {two: [$add, 1, 1]}
  rules: {fails: [$eq, 1, 2], holds: [$lt, 1, two], reads: [$eq, c, 2], wrong_way: [$gt, 1, two]}
  requires:
    half: {term: [$ratio, 3, 2], domain: int}
    guarded: {term: [$ratio, 3, 2], domain: int, when: [[$gt, two, 3]]}
    whole: {term: [$ratio, 4, two], domain: int}
    under: {term: [$ratio, 3, 2], domain: int, when: [[$gt, two, 1]]}
    unreached: {term: [$ratio, 1, 0], domain: int, when: [[$lt, two, 0]]}
  accepts: {a: [c]}
`;
    expect(problems(text)).toEqual([
      "requires.half never_holds",
      "requires.under never_holds",
      "rules.fails never_holds",
      "rules.wrong_way never_holds",
    ]);
  });

  it("reports no never_holds for a check that reads a sym outside its own membership: a consequence", () => {
    const text = `
contract:
  for_some: {c: {domain: int}}
  let: {odd: {be: [$ratio, 3, 2], domain: int}, twice: [$mul, odd, 2]}
  rules: {r: [$eq, odd, 2], u: [$eq, twice, 4]}
  requires: {q: {term: [$mul, odd, 2], domain: int, ge: 5}}
  accepts: {a: [c]}
`;
    expect(problems(text)).toEqual(["let.odd operand_domain"]);
  });

  it("keeps no rule or declared requirement over constants alone that holds", () => {
    const r = resolved(`
contract:
  params: {tile: {domain: int, ge: 1}}
  for_some: {h: {domain: int}}
  let: {two: [$add, 1, 1]}
  rules: {one_is_less: [$lt, 1, two], tile_fits: [$le, tile, 64], reads: [$eq, h, 2]}
  requires:
    whole: {term: [$ratio, 4, 2], domain: int}
    small: {term: [$mul, tile, 2], domain: int, le: 128}
    guarded: {term: 2, domain: int, when: [[$gt, tile, 1]]}
  accepts: {x: [h]}
instances: {i: {tile: 2}}
`);
    expect(r.system.rules.map((q) => q.name)).toEqual(["tile_fits", "reads"]);
    expect(r.system.requires.map((q) => q.name)).toEqual(["small", "guarded"]);
  });

  it("expands named classes and if's short forms", () => {
    const r = resolved(`
contract:
  params: {tile: {domain: int_ge_1, le: 64}}
  for_some: {h: {domain: int}}
  let: {one: [$if, [$gt, tile, 1]], two: [$if, [$gt, tile, 1], tile]}
  accepts: {a: [h]}
instances: {i: {tile: 2}}
`);
    expect(r.system.params[0]?.membership.data()).toEqual(
      expect.objectContaining({ domain: "int", ge: expect.anything(), le: expect.anything() }),
    );
    expect(r.system.syms.map((s) => printTerm(s.def))).toEqual([
      "[$if, [$gt, tile, 1], 1, 0]",
      "[$if, [$gt, tile, 1], tile, 0]",
    ]);
  });

  it("reports a constant past the bound where its guards hold, at its node, and checks nothing that reads it", () => {
    const text = `
contract:
  params: {t: {domain: int}}
  for_some: {h: {domain: int, ge: 1}}
  let:
    big: {be: [$mul, 4503599627370496, 2], domain: int}
    short: [$add, [$mul, 94906266, 94906266], 1]
    more: [$add, big, 1]
  rules: {small: [$lt, big, 10]}
  requires: {q: {term: [$ratio, 1, [$sub, big, big]], domain: int}}
  accepts:
    x: [h, [$add, h, [$if, [$lt, 1, 0], [$pow, 2, 60], 0]], [$add, h, [$if, [$gt, t, 0], [$pow, 2, 60], 0]], [$add, h, [$if, [$gt, h, 1], [$pow, 2, 60], 0]]]
instances: {i: {t: 1}}
`;
    expect(problems(text)).toEqual(["let.big.be bound", "let.short.$add[0] bound"]);
  });

  it("decides a power from sizes, so [$pow, 9, [$pow, 9, 9]] is past the bound at once", () => {
    const start = Date.now();
    expect(
      problems("contract: {for_some: {h: {domain: int}}, let: {big: [$pow, 9, [$pow, 9, 9]]}, accepts: {a: [h]}}"),
    ).toEqual(["let.big bound"]);
    expect(
      problems(
        "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, [$pow, -1, [$pow, 9, 9]], [$pow, 1/2, 53]]}}",
      ),
    ).toEqual(["accepts.a[2] bound"]);
    expect(Date.now() - start).toBeLessThan(1000);
  });
});

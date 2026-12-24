import { describe, expect, it } from "vitest";
import { readCase } from "./read.js";

function problems(text: string): string[] {
  const r = readCase(text);
  return r.ok ? [] : r.problems.map((p) => `${p.at} ${p.code}`);
}

describe("readCase", () => {
  it("reads a valid case into its tree", () => {
    const r = readCase(
      "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, 3]}}\ninvocations: {i: {shapes: {a: [1, 3/2]}}}",
    );
    expect(r.ok).toBe(true);
    if (!r.ok) return;
    expect(r.tree.contract.accepts[0]?.value.map((e) => e.at)).toEqual(["accepts.a[0]", "accepts.a[1]"]);
    expect(r.tree.invocations[0]?.value.shapes[0]?.value.map((v) => v.value.toString())).toEqual(["1", "3/2"]);
  });

  it("reports a YAML problem alone, at $case", () => {
    expect(problems("contract: {colour: red}\ncontract: {}")).toEqual(["$case yaml"]);
  });

  it("reports every position's problem, ordered by path", () => {
    const text = `
contract:
  params:
    k: {domain: int, ge: two}
  for_some:
    h: {domain: int, colour: red}
    w: [int]
    d: {ge: 1}
  accepts:
    a: ["($add h", ($add h w $x), ($neg h w), ($add h true)]
`;
    expect(problems(text)).toEqual([
      "accepts.a[0] syntax",
      "accepts.a[1].$add[2] syntax",
      "accepts.a[2] arity",
      "accepts.a[3].$add[1] reserved_name",
      "for_some.d.domain missing_key",
      "for_some.h.colour unknown_key",
      "for_some.w wrong_kind",
      "params.k.ge not_a_number",
    ]);
  });

  it("reserves YAML's words and Python's keywords, as keys and in expressions", () => {
    const text =
      "contract: {for_some: {off: {domain: int}, class: {domain: int}, n: {domain: int}}, let: {type: ($add n 1)}, accepts: {a: [off, n], y: [($add class 1)]}}";
    expect(problems(text)).toEqual([
      "accepts.a[0] reserved_name",
      "accepts.y[0].$add[0] reserved_name",
      "for_some.class reserved_name",
      "for_some.off reserved_name",
      "let.type reserved_name",
    ]);
  });

  it("takes an operator's word as a name, but not if, a Python keyword", () => {
    const text =
      "contract: {for_some: {max: {domain: int}, div: {domain: int}, if: {domain: int}}, let: {neg: ($neg max)}, accepts: {a: [($max max div), neg, ($add if 1)]}}";
    expect(problems(text)).toEqual(["accepts.a[2].$add[0] reserved_name", "for_some.if reserved_name"]);
  });

  it("reads a name that breaks lowercase snake_case as syntax", () => {
    const text =
      "contract: {for_some: {_p: {domain: int}, a__b: {domain: int}, c_: {domain: int}, n: {domain: int}}, rules: {On: ($eq n 1)}, accepts: {a: [n, ($add Off 1)]}}";
    expect(problems(text)).toEqual([
      "accepts.a[1].$add[0] syntax",
      "for_some._p syntax",
      "for_some.a__b syntax",
      "for_some.c_ syntax",
      "rules.On syntax",
    ]);
  });

  it("requires a shape, and the kinds of words", () => {
    expect(problems("contract: {for_some: {h: {domain: 5, latent: yes}}}")).toEqual([
      "accepts missing_key",
      "for_some.h.domain wrong_kind",
      "for_some.h.latent wrong_kind",
    ]);
  });

  it("checks every term, a list with its own problem too, and $ in a name position", () => {
    const text = `
contract:
  for_some: {a: {domain: int}, $b: {domain: int}}
  accepts: {x: [($add ($neg a a) true), ($neg a true), (foo $x), ()]}
`;
    expect(problems(text)).toEqual([
      "accepts.x[0].$add[0] arity",
      "accepts.x[0].$add[1] reserved_name",
      "accepts.x[1] arity",
      "accepts.x[1].$neg[1] reserved_name",
      "accepts.x[2] syntax",
      "accepts.x[2].foo[0] syntax",
      "accepts.x[3] syntax",
      "for_some.$b syntax",
    ]);
  });

  it("wants a bool for latent and a domain in a let map", () => {
    expect(
      problems(
        "contract: {for_some: {a: {domain: int, latent: maybe}}, let: {s: {be: ($mul a 2)}}, accepts: {x: [a]}}",
      ),
    ).toEqual(["for_some.a.latent wrong_kind", "let.s.domain missing_key"]);
  });

  it("reads any name as an invocation's id, and refuses a capital", () => {
    const r = readCase(
      "contract: {for_some: {a: {domain: int}}, accepts: {x: [a]}}\ninvocations: {two_and_three: {shapes: {x: [2]}}}",
    );
    expect(r.ok).toBe(true);
    expect(
      problems(
        "contract: {for_some: {a: {domain: int}}, accepts: {x: [a]}}\ninvocations: {twoAndThree: {shapes: {x: [2]}}}",
      ),
    ).toEqual(["$case.invocations.twoAndThree syntax"]);
  });

  it("reads expressions: a float is syntax, a bool reserved, a list the wrong kind", () => {
    expect(problems("contract: {for_some: {}, accepts: {a: [1.5, true, [1], 4]}}")).toEqual([
      "accepts.a[0] syntax",
      "accepts.a[1] reserved_name",
      "accepts.a[2] wrong_kind",
    ]);
  });

  it("reports a number written past the bound, checked once reduced, in a number position and in an expression", () => {
    const text = `
contract:
  for_some:
    h: {domain: int, ge: "-9007199254740992", le: "18014398509481982/2"}
  accepts:
    x: [h, ($mul h 1/9007199254740992), ($mul h -18014398509481982/2), ($add h 9007199254740993)]
`;
    expect(problems(text)).toEqual(["accepts.x[1].$mul[1] bound", "accepts.x[3].$add[1] bound", "for_some.h.ge bound"]);
  });

  it("reports a YAML integer past the bound as yaml, and reads one at the bound", () => {
    expect(problems("contract: {for_some: {h: {domain: int, le: 9007199254740992}}, accepts: {a: [h]}}")).toEqual([
      "$case yaml",
    ]);
    expect(problems("contract: {for_some: {h: {domain: int, le: 9007199254740991}}, accepts: {a: [h]}}")).toEqual([]);
  });
});

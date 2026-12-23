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
    expect(r.tree.contract.accepts[0]?.value.map((e) => e.at)).toEqual([
      "contract.accepts.a[0]",
      "contract.accepts.a[1]",
    ]);
    expect(r.tree.invocations[0]?.value.shapes[0]?.value.map((v) => v.value.toString())).toEqual(["1", "3/2"]);
  });

  it("reports a YAML problem alone, at (root)", () => {
    expect(problems("contract: {colour: red}\ncontract: {}")).toEqual(["(root) yaml"]);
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
    a: ["(+ h", (+ h w $x), (neg h w), (+ h true)]
`;
    expect(problems(text)).toEqual([
      "contract.accepts.a[0] syntax",
      "contract.accepts.a[1]/2 syntax",
      "contract.accepts.a[2] arity",
      "contract.accepts.a[3]/1 reserved_name",
      "contract.for_some.d.domain missing_key",
      "contract.for_some.h.colour unknown_key",
      "contract.for_some.w wrong_kind",
      "contract.params.k.ge not_a_number",
    ]);
  });

  it("reserves YAML's words and Python's keywords, as keys and in expressions", () => {
    const text =
      "contract: {for_some: {off: {domain: int}, class: {domain: int}, n: {domain: int}}, let: {type: (+ n 1)}, accepts: {a: [off, n], y: [(+ class 1)]}}";
    expect(problems(text)).toEqual([
      "contract.accepts.a[0] reserved_name",
      "contract.accepts.y[0]/0 reserved_name",
      "contract.for_some.class reserved_name",
      "contract.for_some.off reserved_name",
      "contract.let.type reserved_name",
    ]);
  });

  it("reads a name that breaks lowercase snake_case as syntax", () => {
    const text =
      "contract: {for_some: {_p: {domain: int}, a__b: {domain: int}, c_: {domain: int}, n: {domain: int}}, rules: {On: (= n 1)}, accepts: {a: [n, (+ Off 1)]}}";
    expect(problems(text)).toEqual([
      "contract.accepts.a[1]/0 syntax",
      "contract.for_some._p syntax",
      "contract.for_some.a__b syntax",
      "contract.for_some.c_ syntax",
      "contract.rules.On syntax",
    ]);
  });

  it("requires a shape, and the kinds of words", () => {
    expect(problems("contract: {for_some: {h: {domain: 5, latent: yes}}}")).toEqual([
      "contract.accepts missing_key",
      "contract.for_some.h.domain wrong_kind",
      "contract.for_some.h.latent wrong_kind",
    ]);
  });

  it("checks every term, a list with its own problem too, and $ in a name position", () => {
    const text = `
contract:
  for_some: {a: {domain: int}, $b: {domain: int}}
  accepts: {x: [(+ (neg a a) true), (neg a true), (foo $x), ()]}
`;
    expect(problems(text)).toEqual([
      "contract.accepts.x[0]/0 arity",
      "contract.accepts.x[0]/1 reserved_name",
      "contract.accepts.x[1] arity",
      "contract.accepts.x[1]/1 reserved_name",
      "contract.accepts.x[2] syntax",
      "contract.accepts.x[2]/0 syntax",
      "contract.accepts.x[3] syntax",
      "contract.for_some.$b syntax",
    ]);
  });

  it("wants a bool for latent and a domain in a let map", () => {
    expect(
      problems("contract: {for_some: {a: {domain: int, latent: maybe}}, let: {s: {be: (* a 2)}}, accepts: {x: [a]}}"),
    ).toEqual(["contract.for_some.a.latent wrong_kind", "contract.let.s.domain missing_key"]);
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
    ).toEqual(["invocations.twoAndThree syntax"]);
  });

  it("reads expressions: a float is syntax, a bool reserved, a list the wrong kind", () => {
    expect(problems("contract: {for_some: {}, accepts: {a: [1.5, true, [1], 4]}}")).toEqual([
      "contract.accepts.a[0] syntax",
      "contract.accepts.a[1] reserved_name",
      "contract.accepts.a[2] wrong_kind",
    ]);
  });

  it("reports a number written past the bound, checked once reduced, in a number position and in an expression", () => {
    const text = `
contract:
  for_some:
    h: {domain: int, ge: "-9007199254740992", le: "18014398509481982/2"}
  accepts:
    x: [h, (* h 1/9007199254740992), (* h -18014398509481982/2), (+ h 9007199254740993)]
`;
    expect(problems(text)).toEqual([
      "contract.accepts.x[1]/1 bound",
      "contract.accepts.x[3]/1 bound",
      "contract.for_some.h.ge bound",
    ]);
  });

  it("reports a YAML integer past the bound as yaml, and reads one at the bound", () => {
    expect(problems("contract: {for_some: {h: {domain: int, le: 9007199254740992}}, accepts: {a: [h]}}")).toEqual([
      "(root) yaml",
    ]);
    expect(problems("contract: {for_some: {h: {domain: int, le: 9007199254740991}}, accepts: {a: [h]}}")).toEqual([]);
  });
});

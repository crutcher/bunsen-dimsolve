import { describe, expect, it } from "vitest";
import { readCase, readCaseNode } from "./read.js";
import { readYaml } from "./yaml.js";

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

  it("reads ne as a number or a list of numbers, as written, each item a number position", () => {
    const r = readCase(
      "contract: {for_some: {h: {domain: int, ne: [3, 2]}, g: {domain: int, ne: []}}, accepts: {a: [h, g]}}",
    );
    expect(r.ok).toBe(true);
    if (!r.ok) return;
    const ne = r.tree.contract.forSome.map((e) => e.value.ne);
    expect(ne.map((n) => n?.at)).toEqual(["for_some.h.ne", "for_some.g.ne"]);
    expect(ne.map((n) => (Array.isArray(n?.value) ? n.value.map(String) : n?.value))).toEqual([["3", "2"], []]);
    expect(
      problems(
        "contract: {params: {j: {domain: int, ne: {a: 1}}, m: {domain: int, ne: [1, two, 3.5]}}, for_some: {}, accepts: {a: [j, m]}}",
      ),
    ).toEqual(["params.j.ne not_a_number", "params.m.ne[1] not_a_number", "params.m.ne[2] not_a_number"]);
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
    a: ["($add h w)", [$add, h, w, $x], [$neg, h, w], [$add, h, true]]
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
      "contract: {for_some: {off: {domain: int}, class: {domain: int}, n: {domain: int}}, let: {type: [$add, n, 1]}, accepts: {a: [off, n], y: [[$add, class, 1]]}}";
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
      "contract: {for_some: {max: {domain: int}, div: {domain: int}, if: {domain: int}}, let: {neg: [$neg, max]}, accepts: {a: [[$max, max, div], neg, [$add, if, 1]]}}";
    expect(problems(text)).toEqual(["accepts.a[2].$add[0] reserved_name", "for_some.if reserved_name"]);
  });

  it("reads a name that breaks lowercase snake_case as syntax", () => {
    const text =
      "contract: {for_some: {_p: {domain: int}, a__b: {domain: int}, c_: {domain: int}, n: {domain: int}}, rules: {On: [$eq, n, 1]}, accepts: {a: [n, [$add, Off, 1]]}}";
    expect(problems(text)).toEqual([
      "accepts.a[1].$add[0] syntax",
      "for_some._p syntax",
      "for_some.a__b syntax",
      "for_some.c_ syntax",
      "rules.On syntax",
    ]);
  });

  it("requires a shape, and the kinds of words", () => {
    expect(problems("contract: {for_some: {h: {domain: 5, witness: 1}}}")).toEqual([
      "accepts missing_key",
      "for_some.h.domain wrong_kind",
      "for_some.h.witness wrong_kind",
    ]);
  });

  it("checks every term, a term with its own problem too, nothing in a list headed by no operator, and $ in a name position", () => {
    const text = `
contract:
  for_some: {a: {domain: int}, $b: {domain: int}}
  accepts: {x: [[$add, [$neg, a, a], true], [$neg, a, true], [foo, $x], [], [[$neg, a], b], [$foo, a]]}
`;
    expect(problems(text)).toEqual([
      "accepts.x[0].$add[0] arity",
      "accepts.x[0].$add[1] reserved_name",
      "accepts.x[1] arity",
      "accepts.x[1].$neg[1] reserved_name",
      "accepts.x[2] syntax",
      "accepts.x[3] syntax",
      "accepts.x[4] syntax",
      "accepts.x[5] syntax",
      "for_some.$b syntax",
    ]);
  });

  it("wants a string for witness and a domain in a let map", () => {
    expect(
      problems(
        "contract: {for_some: {a: {domain: int, witness: true}}, let: {s: {be: [$mul, a, 2]}}, accepts: {x: [a]}}",
      ),
    ).toEqual(["for_some.a.witness wrong_kind", "let.s.domain missing_key"]);
  });

  it("leaves the witness word to resolve, and knows latent as no key", () => {
    expect(problems("contract: {for_some: {a: {domain: int, witness: hidden}}, accepts: {x: [a]}}")).toEqual([]);
    expect(problems("contract: {for_some: {a: {domain: int, latent: true}}, accepts: {x: [a]}}")).toEqual([
      "for_some.a.latent unknown_key",
    ]);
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

  it("reads expressions: a float is syntax, a bool reserved, a map the wrong kind, a list headed by no operator syntax", () => {
    expect(problems("contract: {for_some: {}, accepts: {a: [1.5, true, {b: 1}, [1], 4]}}")).toEqual([
      "accepts.a[0] syntax",
      "accepts.a[1] reserved_name",
      "accepts.a[2] wrong_kind",
      "accepts.a[3] syntax",
    ]);
  });

  it("reads each argument of a term as an expression position of its own", () => {
    expect(
      problems(
        'contract: {for_some: {a: {domain: int}}, accepts: {x: [[$add, a, {b: 1}], [$add, a, 1.5], [$add, a, true], "($add a a)"]}}',
      ),
    ).toEqual([
      "accepts.x[0].$add[1] wrong_kind",
      "accepts.x[1].$add[1] syntax",
      "accepts.x[2].$add[1] reserved_name",
      "accepts.x[3] syntax",
    ]);
  });

  it("reports a number written past the bound, checked once reduced, in a number position and in an expression", () => {
    const text = `
contract:
  for_some:
    h: {domain: int, ge: "-9007199254740992", le: "18014398509481982/2"}
  accepts:
    x: [h, [$mul, h, 1/9007199254740992], [$mul, h, -18014398509481982/2], [$add, h, "9007199254740993"]]
`;
    expect(problems(text)).toEqual(["accepts.x[1].$mul[1] bound", "accepts.x[3].$add[1] bound", "for_some.h.ge bound"]);
  });

  it("keeps an instance's own problems as that instance's, and leaves the case valid", () => {
    const r = readCase(`
contract: {params: {k: {domain: int}}, for_some: {}, accepts: {a: [k]}}
instances:
  ok: {k: "6/4"}
  word: {k: two, true: 1}
  huge: {k: "9007199254740992"}
  flat: [1]
`);
    expect(r.ok).toBe(true);
    if (!r.ok) return;
    const shown = r.tree.instances?.map((i) =>
      i.value.ok
        ? `${i.name} ${i.value.values.map((v) => `${v.name}=${v.value.value}`)}`
        : `${i.name}: ${i.value.problems.map((p) => `${p.at} ${p.code}`).join(", ")}`,
    );
    expect(shown).toEqual([
      "ok k=3/2",
      "word: $case.instances.word.k not_a_number, $case.instances.word.true reserved_name",
      "huge: $case.instances.huge.k bound",
      "flat: $case.instances.flat wrong_kind",
    ]);
  });

  it("leaves a problem with an instance's name, or with instances as a whole, the case's", () => {
    expect(problems("contract: {for_some: {}, accepts: {a: [1]}}\ninstances: {Big: {k: two}}")).toEqual([
      "$case.instances.Big syntax",
    ]);
    expect(problems("contract: {for_some: {}, accepts: {a: [1]}}\ninstances: [1]")).toEqual([
      "$case.instances wrong_kind",
    ]);
  });

  it("reports a YAML integer past the bound as yaml, and reads one at the bound", () => {
    expect(problems("contract: {for_some: {h: {domain: int, le: 9007199254740992}}, accepts: {a: [h]}}")).toEqual([
      "$case yaml",
    ]);
    expect(problems("contract: {for_some: {h: {domain: int, le: 9007199254740991}}, accepts: {a: [h]}}")).toEqual([]);
  });

  it("keeps a contract's name, label and description, at their paths, and a name in no namespace", () => {
    const r = readCase(`
contract:
  name: pad
  label: "Padding: one past the given dim"
  description: |
    The yielded dim, ≥ 1.

    One past the accepted one.
  for_some: {pad: {domain: int}}
  accepts: {t: [pad]}
`);
    expect(r.ok).toBe(true);
    if (!r.ok) return;
    const c = r.tree.contract;
    expect(c.name).toEqual({ value: "pad", at: "name" });
    expect([c.label?.value.text, c.label?.at]).toEqual(["Padding: one past the given dim", "label"]);
    expect([c.description?.value.text, c.description?.at]).toEqual([
      "The yielded dim, ≥ 1.\n\nOne past the accepted one.\n",
      "description",
    ]);
    const bare = readCase("contract: {for_some: {h: {domain: int}}, accepts: {t: [h]}}");
    expect(bare.ok && ["name", "label", "description"].filter((k) => k in bare.tree.contract)).toEqual([]);
  });

  it("reads the name as a name position: syntax, or reserved_name for a reserved word, a bool or a null", () => {
    const at = (name: string) => problems(`contract: {name: ${name}, for_some: {}, accepts: {t: [1]}}`);
    expect(at("Pad")).toEqual(["name syntax"]);
    expect(at("3")).toEqual(["name syntax"]);
    expect(at("[pad]")).toEqual(["name syntax"]);
    expect(at("off")).toEqual(["name reserved_name"]);
    expect(at("class")).toEqual(["name reserved_name"]);
    expect(at("true")).toEqual(["name reserved_name"]);
    expect(at("~")).toEqual(["name reserved_name"]);
  });

  it("reads a label and a description as text positions: a string, else wrong_kind, and text_form for one that breaks the rules", () => {
    const at = (key: string, value: string) =>
      problems(`contract: {${key}: ${value}, for_some: {}, accepts: {t: [1]}}`);
    for (const key of ["label", "description"]) {
      expect(at(key, '"3"')).toEqual([]);
      for (const v of ["3", "1.5", "true", "~", "[a]", "{a: b}"]) expect(at(key, v)).toEqual([`${key} wrong_kind`]);
      expect(at(key, '"a\\tb"')).toEqual([`${key} text_form`]);
      expect(at(key, '"a\\u0085b"')).toEqual([`${key} text_form`]);
    }
    expect(at("label", '"two\\nlines"')).toEqual(["label text_form"]);
    expect(at("description", '"two\\nlines"')).toEqual([]);
    expect(at("label", JSON.stringify("é".repeat(80)))).toEqual([]);
    expect(at("label", JSON.stringify("é".repeat(81)))).toEqual(["label text_form"]);
  });

  it("orders the three keys' problems with the rest, by path", () => {
    expect(
      problems('contract: {name: Pad, label: 7, description: "a\\tb", for_some: {h: {domain: 5}}, accepts: {t: [h]}}'),
    ).toEqual(["description text_form", "for_some.h.domain wrong_kind", "label wrong_kind", "name syntax"]);
  });
});

describe("readCaseNode", () => {
  it("reads a document already read as YAML as readCase reads its text, and a YAML failure as yaml at $case", () => {
    const text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, off]}}";
    expect(readCaseNode(readYaml(text))).toEqual(readCase(text));
    expect(readCaseNode({ message: "a key written twice" })).toEqual({
      ok: false,
      problems: [{ at: "$case", code: "yaml", message: "a key written twice" }],
    });
  });
});

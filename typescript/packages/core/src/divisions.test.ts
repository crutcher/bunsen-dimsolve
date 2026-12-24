import { describe, expect, it } from "vitest";
import {
  compareUnknowns,
  isVariableKey,
  openDivisions,
  openSystem,
  syntheticOwner,
  syntheticPath,
  systemTerms,
  unknownKey,
  unknownOf,
} from "./divisions.js";
import { printTerm, type Term } from "./system.js";
import { resolvedCase } from "./testing/cases.js";

function divisions(text: string): string[] {
  const s = resolvedCase(text).system;
  return openDivisions(s, systemTerms(s)).divisions.map(
    (d) => `${d.at} ${printTerm(d.dividend)} ${d.divisor === undefined ? 1 : printTerm(d.divisor)} ${d.equation}`,
  );
}

describe("systemTerms", () => {
  it("gives every compound term in path order, an $if's relation's sides among them", () => {
    const s = resolvedCase(
      "contract: {for_some: {h: {domain: int}}, accepts: {x: [h, [$if, [$lt, [$mul, 2, h], 9], 1, [$add, h, 1]]]}, yields: {a: [[$neg, h]]}}",
    ).system;
    expect([...systemTerms(s).keys()]).toEqual([
      "accepts.x[1]",
      "accepts.x[1].$if[0].$lt[0]",
      "accepts.x[1].$if[2]",
      "yields.a[0]",
    ]);
  });
});

describe("openDivisions", () => {
  it("opens a division whose dividend reads a variable, through syms, and whose divisor reads none", () => {
    const text = `
contract:
  params: {t: {domain: int_ge_1}}
  for_some: {h: {domain: int}, w: {domain: int_ge_1}}
  let: {s: [$mul, h, 2]}
  accepts: {x: [h, w, [$div, s, t], [$div, 64, t], [$mod, h, w]]}
instances: {i: {t: 2}}
`;
    expect(divisions(text)).toEqual(["accepts.x[2] s t accepts.x[2].$div[0]"]);
  });

  it("makes one division of terms whose dividends and divisors print the same, at the first in path order", () => {
    const text = `
contract:
  for_some: {h: {domain: int}}
  accepts: {x: [h, [$mod, h, 32], [$div, h, 32], [$floor, h], [$div, h, 1], [$ceil, h]]}
`;
    expect(divisions(text)).toEqual([
      "accepts.x[1] h 32 accepts.x[1].$mod[0]",
      "accepts.x[3] h 1 accepts.x[3].$floor[0]",
      "accepts.x[5] h 1 accepts.x[5].$ceil[0]",
    ]);
  });
});

describe("unknowns", () => {
  it("key a variable by its name and a part by its division, and read the key back", () => {
    const q = { kind: "part", part: "quotient", division: "accepts.a[0]" } as const;
    expect(unknownKey(q)).toBe("quotient accepts.a[0]");
    expect(unknownOf(unknownKey(q))).toEqual(q);
    expect(unknownOf("h")).toEqual({ kind: "variable", name: "h" });
    expect(isVariableKey("h")).toBe(true);
    expect(isVariableKey(unknownKey(q))).toBe(false);
  });

  it("order variables by name, then parts by division, a quotient before its remainder", () => {
    const keys = ["remainder a[1]", "w", "quotient a[1]", "remainder a[0]", "h", "quotient a[0]"];
    expect([...keys].sort(compareUnknowns)).toEqual([
      "h",
      "w",
      "quotient a[0]",
      "remainder a[0]",
      "quotient a[1]",
      "remainder a[1]",
    ]);
  });

  it("name the nodes written nowhere by their division", () => {
    expect(syntheticPath("accepts.a[0]", "rest")).toBe("accepts.a[0]#rest");
    expect(syntheticOwner("accepts.a[0]#rest")).toBe("accepts.a[0]");
    expect(syntheticOwner("accepts.a[0].$div[0]")).toBeUndefined();
  });
});

describe("openSystem", () => {
  it("makes each term of an opened division a part, everywhere it is written, and leaves the rest", () => {
    const text = `
contract:
  params: {t: {domain: int_ge_1}}
  for_some: {h: {domain: int}, w: {domain: int}}
  let: {s: [$add, [$div, h, t], 1]}
  rules: {r: [$eq, w, [$mod, h, t]]}
  accepts: {x: [s, [$floor, h], [$div, 64, t]]}
  yields: {y: [[$ceil, h]]}
instances: {i: {t: 2}}
`;
    const o = openSystem(resolvedCase(text).system);
    const kinds = (t: Term): string => (t.kind === "op" ? `[${t.op}, ${t.args.map(kinds).join(", ")}]` : t.kind);
    expect(kinds(o.syms[0]?.def as Term)).toBe("[$add, part, const]");
    expect(o.rules[0]?.rel.rhs.kind).toBe("part");
    expect(o.accepts[0]?.dims.map(kinds)).toEqual(["sym", "part", "[$div, const, param]"]);
    expect(o.yields[0]?.dims.map(kinds)).toEqual(["part"]);
    // A part prints as written; the remainder of [$div, h, t] is the rule's mod.
    expect(printTerm(o.rules[0]?.rel.rhs as Term)).toBe("[$mod, h, t]");
    expect(o.divisions.map((d) => [d.at, d.terms.map((t) => t.at)])).toEqual([
      ["accepts.x[1]", ["accepts.x[1]"]],
      ["let.s.$add[0]", ["let.s.$add[0]", "rules.r.$eq[1]"]],
      ["yields.y[0]", ["yields.y[0]"]],
    ]);
  });

  it("gives each division's defining equation: its dividend, a $ceil's negated, and c·k + m", () => {
    const o = openSystem(
      resolvedCase("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, [$mul, 2, h], 3], [$ceil, h]]}}")
        .system,
    );
    expect(o.divisions.map((d) => [d.equation, printTerm(d.dividend), printTerm(d.rest)])).toEqual([
      [
        "accepts.a[0].$div[0]",
        "[$mul, 2, h]",
        "[$add, [$mul, 3, {quotient: accepts.a[0]}], {remainder: accepts.a[0]}]",
      ],
      ["accepts.a[1].$ceil[0]", "[$neg, h]", "[$add, [$mul, 1, {quotient: accepts.a[1]}], {remainder: accepts.a[1]}]"],
    ]);
    expect(o.divisions[1]?.dividend.at).toBe("accepts.a[1]#dividend");
    expect([o.divisions[0]?.quotient, o.divisions[0]?.remainder]).toEqual([
      "quotient accepts.a[0]",
      "remainder accepts.a[0]",
    ]);
  });

  it("opens a division whose dividend is another division's term, and reads that term's part", () => {
    const o = openSystem(
      resolvedCase("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, [$div, h, 4], 2]]}}").system,
    );
    expect(o.divisions.map((d) => d.at)).toEqual(["accepts.a[0]", "accepts.a[0].$div[0]"]);
    const outer = o.divisions[0]?.dividend;
    expect(outer?.kind === "part" && [outer.part, outer.division]).toEqual(["quotient", "accepts.a[0].$div[0]"]);
  });
});

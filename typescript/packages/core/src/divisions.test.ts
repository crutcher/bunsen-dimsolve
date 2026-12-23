import { describe, expect, it } from "vitest";
import { openDivisions, systemTerms } from "./divisions.js";
import { printTerm } from "./system.js";
import { resolvedCase } from "./testing/cases.js";

function divisions(text: string): string[] {
  const s = resolvedCase(text).system;
  return openDivisions(s, systemTerms(s)).divisions.map(
    (d) => `${d.at} ${printTerm(d.dividend)} ${d.divisor === undefined ? 1 : printTerm(d.divisor)} ${d.equation}`,
  );
}

describe("systemTerms", () => {
  it("gives every compound term in path order, an if's relation's sides among them", () => {
    const s = resolvedCase(
      "contract: {for_some: {h: {domain: int}}, accepts: {x: [h, (if (< (* 2 h) 9) 1 (+ h 1))]}, yields: {a: [(neg h)]}}",
    ).system;
    expect([...systemTerms(s).keys()]).toEqual([
      "contract.accepts.x[1]",
      "contract.accepts.x[1]/0/0",
      "contract.accepts.x[1]/2",
      "contract.yields.a[0]",
    ]);
  });
});

describe("openDivisions", () => {
  it("opens a division whose dividend reads a variable, through syms, and whose divisor reads none", () => {
    const text = `
contract:
  params: {t: {domain: int_ge_1}}
  for_some: {h: {domain: int}, w: {domain: int_ge_1}}
  let: {s: (* h 2)}
  accepts: {x: [h, w, (div s t), (div 64 t), (mod h w)]}
instances: {i: {t: 2}}
`;
    expect(divisions(text)).toEqual(["contract.accepts.x[2] s t contract.accepts.x[2]/0"]);
  });

  it("makes one division of terms whose dividends and divisors print the same, at the first in path order", () => {
    const text = `
contract:
  for_some: {h: {domain: int}}
  accepts: {x: [h, (mod h 32), (div h 32), (floor h), (div h 1), (ceil h)]}
`;
    expect(divisions(text)).toEqual([
      "contract.accepts.x[1] h 32 contract.accepts.x[1]/0",
      "contract.accepts.x[3] h 1 contract.accepts.x[3]/0",
      "contract.accepts.x[5] h 1 contract.accepts.x[5]/0",
    ]);
  });
});

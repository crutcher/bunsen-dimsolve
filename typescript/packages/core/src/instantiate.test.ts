import { describe, expect, it } from "vitest";
import { instantiate } from "./instantiate.js";
import { Rat } from "./rational.js";
import { compile, type ProcessTemplate } from "./template.js";
import { resolvedCase } from "./testing/cases.js";

const REFUSALS = `
contract:
  params:
    tile: {domain: int, ge: 1}
    pad:  {domain: int, ge: 0}
    k:    {domain: int}
  for_some:
    h: {domain: rat}
  rules:
    fits: (= tile (* 4 (+ pad 1)))
  requires:
    whole: {term: (/ tile 8), domain: int}
  accepts:
    a: [h, (/ h k)]
instances: {base: {tile: 8, pad: 1, k: 2}}
`;

function outcome(t: ProcessTemplate, values: Record<string, bigint>) {
  const o = instantiate(t, new Map(Object.entries(values).map(([k, v]) => [k, Rat.of(v)])));
  return o.outcome === "refused" ? `${o.check} ${o.at}${"value" in o ? ` ${o.value}` : ""}` : o.outcome;
}

describe("instantiate", () => {
  const t = compile(resolvedCase(REFUSALS), { level: "L0", extensions: [] });

  it("checks the parameter domain in the spec's order, and reports the first failure", () => {
    expect(outcome(t, { tile: 8n, pad: 1n, k: 2n })).toBe("instantiated");
    expect(outcome(t, { tile: 0n, pad: -1n, k: 2n })).toBe("membership $values.pad -1");
    expect(outcome(t, { tile: 4n, pad: 1n, k: 0n })).toBe("rule contract.rules.fits");
    expect(outcome(t, { tile: 12n, pad: 2n, k: 2n })).toBe("membership contract.requires.whole 3/2");
    expect(outcome(t, { tile: 8n, pad: 1n, k: 0n })).toBe("membership contract.accepts.a[1]/1 0");
  });

  it("passes over a check whose terms have no value, and reports the implied rule inside it", () => {
    const text = `
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}}
  rules: {r: (= (/ 1 k) 1)}
  accepts: {a: [h]}
instances: {i: {k: 0}}
`;
    const u = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(outcome(u, { k: 0n })).toBe("membership contract.rules.r/0/1 0");
  });

  it("refuses a parameter-time node past the bound, with the implied rules in term-path order, its bound first", () => {
    const text = `
contract:
  params: {t: {domain: int, ge: 0}, u: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}}
  let: {s: {be: (^ 2 t), domain: int, ge: 1}}
  rules: {r: (< (* t t t) h)}
  accepts:
    a: [h, (* h (^ 2 t)), (* h s)]
    b: [(* h (/ 1 u)), (* h (if (> u 1) (^ 3 t) 1))]
instances: {i: {t: 0, u: 1}}
`;
    const u = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(outcome(u, { t: 60n, u: 0n })).toBe("bound contract.accepts.a[1]/1");
    expect(outcome(u, { t: 40n, u: 0n })).toBe("membership contract.accepts.b[0]/1/1 0");
    expect(outcome(u, { t: 40n, u: 1n })).toBe("instantiated");
    expect(outcome(u, { t: 40n, u: 2n })).toBe("bound contract.accepts.b[1]/1/1");
    expect(outcome(u, { t: 300000n, u: 2n })).toBe("bound contract.accepts.a[1]/1");
    expect(outcome(u, { t: 300000n, u: 1n })).toBe("bound contract.accepts.a[1]/1");
  });
});

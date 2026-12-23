import { describe, expect, it } from "vitest";
import { compile, type DeterminacyItem } from "./template.js";
import { resolvedCase } from "./testing/cases.js";

const GROUND = `
contract:
  params:
    tile:  {domain: int_ge_1}
    scale: {domain: rat}
  for_some:
    b: {domain: int, ge: 1}
    n: {domain: int, ge: 1}
    w: {domain: int}
  let:
    half: {be: (/ n 2), domain: int}
    step: (/ tile scale)
  rules:
    wide: (= w (* n tile))
  requires:
    ordered: {term: (- n b), domain: int, ge: 0}
  accepts:
    x: [b, b, n]
  yields:
    y: [b, w, half, step]
instances:
  base: {tile: 4, scale: 2}
`;

describe("compile", () => {
  it("gives the complete template, with the cover rule's marks", () => {
    const t = compile(resolvedCase(GROUND), { level: "L0", extensions: [] });
    expect(t.determination.outcome).toBe("solvable");
    const show = (items: readonly DeterminacyItem[] | undefined) =>
      items?.map((i) =>
        i.kind === "requirement" ? `${i.requirement.at}${i.pruned ? " pruned" : ""}` : `block ${i.block.unknowns}`,
      );
    expect(show(t.template.implied)).toEqual(["contract.let.step/1", "contract.yields.y[3]"]);
    expect(show(t.template.determinacy)).toEqual([]);
    expect(show(t.template.call)).toEqual([
      "contract.let.half",
      "contract.yields.y[0] pruned",
      "contract.yields.y[1]",
      "contract.yields.y[2]",
    ]);
    expect(t.signature.rules).toEqual([]);
    expect(t.signature.requires).toEqual([]);
  });

  it("prunes by a declared requirement, and keeps the first of two that cover each other", () => {
    const text = `
contract:
  params: {t: {domain: rat}, k: {domain: rat}}
  for_some: {h: {domain: int}}
  requires: {t_ok: {term: t, domain: rat, gt: 0}}
  let: {a: (/ 1 k), b: (/ 2 k), c: (/ 3 t)}
  accepts: {x: [h]}
instances: {i: {t: 1, k: 1}}
`;
    const t = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(t.template.implied.map((i) => `${i.requirement.at} ${i.pruned}`)).toEqual([
      "contract.let.a/1 false",
      "contract.let.b/1 true",
      "contract.let.c/1 true",
    ]);
    expect(t.signature.requires).toEqual(["t_ok"]);
  });

  it("names in the signature only the rules and declared requirements that read a parameter", () => {
    const text = `
contract:
  params: {tile: {domain: int, ge: 1}}
  for_some: {h: {domain: int, ge: 1}}
  rules: {one_is_less: (< 1 2), tile_fits: (<= tile 64), reads: (<= h tile)}
  requires:
    whole: {term: (/ 4 2), domain: int}
    small: {term: (* tile 2), domain: int, le: 128}
  accepts: {x: [h, (* h tile)]}
instances: {i: {tile: 2}}
`;
    const t = compile(resolvedCase(text), { level: "L0", extensions: [] });
    expect(t.signature.rules).toEqual(["tile_fits"]);
    expect(t.signature.requires).toEqual(["small"]);
  });

  it("leaves determinacy out when the determination is not solvable", () => {
    const t = compile(resolvedCase("contract: {for_some: {h: {domain: int}}, yields: {y: [(* 2 h)]}}"), {
      level: "L0",
      extensions: [],
    });
    expect(t.determination.outcome).toBe("beyond_profile");
    expect(t.template.determinacy).toBeUndefined();
    expect(t.template.call.map((i) => i.requirement.at)).toEqual(["contract.yields.y[0]"]);
  });
});

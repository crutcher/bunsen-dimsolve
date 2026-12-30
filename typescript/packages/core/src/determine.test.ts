import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import {
  type Binding,
  type Determination,
  type DeterminedCase,
  determine,
  equationReads,
  equations,
  firstPath,
  pieces,
  replaceTerm,
} from "./determine.js";
import { compareUnknowns } from "./divisions.js";
import { CONSTANTS_ONLY, Evaluator } from "./evaluate.js";
import { requirementAt, requirementMembership, stepRequirements } from "./invert.js";
import { compareText } from "./path.js";
import type { Profile } from "./profile.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { runResolved, writeYaml } from "./result.js";
import { printRel, printTerm, readsVariables, type Term } from "./system.js";
import {
  arbCaseText,
  arbL1CaseText,
  arbL2CaseText,
  arbL3CaseText,
  arbL4CaseText,
  arbL5CaseText,
} from "./testing/arbitraries.js";
import { onlyCase, resolvedCase } from "./testing/cases.js";

const L0: Profile = { level: "L0", extensions: [] };

function bindings(text: string): string[] {
  const d = determine(resolvedCase(text).system, L0);
  if (d.outcome !== "solvable") throw new Error(d.outcome);
  return onlyCase(d.reference).bindings.map((b) => `${b.round} ${b.unknown} ${b.at}`);
}

describe("determine at L0", () => {
  it("reads directly in round 0, from the first dim in path order", () => {
    expect(bindings("contract: {for_some: {b: {domain: int}}, accepts: {x: [b], a: [b]}}")).toEqual([
      "0 b accepts.a[0]",
    ]);
  });

  it("binds by equality rules in rounds, either side, through syms, first rule in path order", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: [$mul, 2, n]}
  rules:
    wide: [$eq, twice_n, w]
    half: [$eq, [$add, b, c], n]
    same: [$eq, w, [$mul, 2, [$add, b, c]]]
  accepts: {x: [b, c, [$add, b, c]]}
`;
    // spec/levels.md, L0: `same` reads only b and c, bound in round 0, so it binds w in round 1, before `wide`.
    expect(bindings(text)).toEqual(["0 b accepts.x[0]", "0 c accepts.x[1]", "1 n rules.half", "1 w rules.same"]);
  });

  it("binds only from variables bound in earlier rounds", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}
  rules: {a_w: [$eq, w, [$add, n, 1]], b_n: [$eq, n, b]}
  accepts: {x: [b]}
`;
    expect(bindings(text)).toEqual(["0 b accepts.x[0]", "1 n rules.b_n", "2 w rules.a_w"]);
  });

  it("evaluates operators and relations above L0 forward, over values bound", () => {
    const text = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}}
  let: {big: [$max, h, w]}
  rules: {tall: [$ge, h, w], half: [$eq, n, [$div, h, 2]], even: [$eq, 0, [$mod, w, 2]]}
  accepts: {x: [h, w, big, [$pow, w, 2], [$if, [$gt, h, 4], [$abs, [$sub, h, w]], 1]]}
`;
    expect(bindings(text)).toEqual(["0 h accepts.x[0]", "0 w accepts.x[1]", "1 n rules.half"]);
  });

  it("is beyond L0 for an unknown it can't bind, stuck on a term above the level, and for an internal one", () => {
    const sys = (t: string) => resolvedCase(t).system;
    const inversion = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, h, 1]]}}"), L0);
    expect(inversion).toMatchObject({ outcome: "beyond_profile", needs: { level: "L1" }, at: "for_some.h" });
    const stuck = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, 1, [$abs, h]]]}}"), L0);
    expect(stuck).toMatchObject({ outcome: "beyond_profile", needs: { level: "L4" }, at: "accepts.a[0]" });
    const nested = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}}
  let: {sq: [$pow, w, 2]}
  rules: {r: [$eq, h, [$abs, sq]]}
  accepts: {a: [h]}
`;
    expect(determine(sys(nested), L0)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L5" },
      at: "rules.r",
    });
    // An internal variable the rounds leave unbound needs `latent`; one they bind needs nothing more.
    const unbound = "contract: {for_some: {h: {domain: int}, g: {domain: int}}, accepts: {a: [h]}}";
    expect(determine(sys(unbound), L0)).toEqual({
      outcome: "beyond_profile",
      needs: { level: "L2", extensions: ["latent"] },
      at: "for_some.g",
    });
    const bound = "contract: {for_some: {h: {domain: int, witness: internal}}, accepts: {a: [h]}}";
    expect(determine(sys(bound), L0)).toMatchObject({ outcome: "solvable" });
  });

  it("checks every equation that binds nothing: dims, equality rules, and opened divisions' defining equations", () => {
    const text = `
contract:
  params: {t: {domain: int_ge_1}}
  for_some: {h: {domain: int}, w: {domain: int}}
  rules: {same: [$eq, w, h], fixed: [$eq, t, 4], two: [$eq, [$mod, h, 2], 0]}
  accepts: {x: [h, [$add, h, 1]]}
  yields: {y: [[$ceil, [$ratio, w, 2]]]}
instances: {i: {t: 4}}
`;
    const d = determine(resolvedCase(text).system, L0);
    expect(d.outcome === "solvable" && onlyCase(d.reference).checks).toEqual([
      "accepts.x[1]",
      "rules.fixed",
      "rules.two",
      "rules.two.$eq[0].$mod[0]",
      "yields.y[0].$ceil[0]",
    ]);
  });
});

const L1: Profile = { level: "L1", extensions: [] };

function at1(text: string) {
  return determine(resolvedCase(text).system, L1);
}

function bindings1(text: string): string[] {
  const d = at1(text);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return onlyCase(d.reference).bindings.map((b) => `${b.round} ${b.unknown} ${b.at}`);
}

function conditions1(text: string): string[] {
  const d = at1(text);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return d.reference.conditions.map((c) => c.at);
}

const VARS = "for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat}}";

describe("determine at L1", () => {
  it("inverts $add, $sub, $neg, $mul and $ratio, either side of a rule, and through syms", () => {
    for (const dim of [
      "[$add, 2, h]",
      "[$sub, 2, h]",
      "[$sub, h, 2]",
      "[$neg, h]",
      "[$mul, 3, h]",
      "[$ratio, h, 3]",
      "[$ratio, 3, h]",
      "s",
    ]) {
      const text = `contract: {for_some: {h: {domain: rat}}, let: {s: [$add, h, 1]}, accepts: {a: [${dim}]}}`;
      expect(bindings1(text), dim).toEqual(["1 h accepts.a[0]"]);
    }
    expect(
      bindings1(`contract: {for_some: {h: {domain: rat}}, rules: {r: [$eq, 4, [$mul, h, 2]]}, accepts: {a: [1]}}`),
    ).toEqual(["1 h rules.r"]);
  });

  it("runs L0's rounds first, then one round of inversion, then L0's again, and numbers only rounds that bind", () => {
    // spec/levels.md, L1: b := a₀, then L0 binds x by twice, though a₁ comes first in path order.
    const text = `
contract:
  for_some: {b: {domain: int}, x: {domain: int}, y: {domain: int}, z: {domain: int}}
  rules: {twice: [$eq, x, [$mul, 2, b]], after: [$eq, z, [$add, y, 1]]}
  accepts: {a: [b, [$add, x, b], [$mul, 3, y]]}
`;
    expect(bindings1(text)).toEqual(["0 b accepts.a[0]", "1 x rules.twice", "2 y accepts.a[2]", "3 z rules.after"]);
    const d = at1(text);
    expect(d.outcome === "solvable" && onlyCase(d.reference).checks).toEqual(["accepts.a[1]"]);
  });

  it("binds each variable from the first equation in path order that defines it", () => {
    expect(
      bindings1(`contract: {${VARS}, accepts: {b: [[$add, h, 1], w, n], a: [[$mul, 2, h], [$sub, w, n]]}}`),
    ).toEqual(["0 w accepts.b[1]", "0 n accepts.b[2]", "1 h accepts.a[0]"]);
  });

  it("never defines through a constant zero: an other factor, a numerator, or the value a quotient must take", () => {
    const beyond = (dims: string, rules = "{}") =>
      at1(`contract: {${VARS}, rules: ${rules}, accepts: {a: [w, n, ${dims}]}}`).outcome;
    expect(beyond("[$mul, h, 0]")).toBe("beyond_profile");
    expect(beyond("[$mul, h, [$sub, w, w]]")).toBe("solvable"); // w is bound at the call: checked there
    expect(beyond("[$ratio, 0, h]")).toBe("beyond_profile");
    expect(beyond("1", "{r: [$eq, [$ratio, 6, h], 0]}")).toBe("beyond_profile");
    expect(beyond("1", "{r: [$eq, [$add, [$ratio, 6, h], 1], 1]}")).toBe("beyond_profile");
    expect(beyond("1", "{r: [$eq, [$add, [$ratio, 6, h], 1], 2]}")).toBe("solvable");
    // Over a numerator read at the call, 0 / h is 0 for every h: the call decides.
    expect(beyond("1", "{r: [$eq, [$ratio, [$sub, n, 6], h], 0]}")).toBe("solvable");
    // A zero factor, then a later equation in path order that defines h.
    expect(bindings1(`contract: {${VARS}, accepts: {a: [w, n, [$mul, h, 0], [$add, h, 1]]}}`)).toContain(
      "1 h accepts.a[3]",
    );
  });

  it("publishes each nonzero over parameters as a determinacy condition, by at, but not a divisor's own", () => {
    const text = `
contract:
  params: {t: {domain: int}, k: {domain: rat}}
  ${VARS}
  let: {tt: [$mul, t, 2]}
  rules: {ratio: [$eq, [$ratio, k, h], w]}
  accepts: {a: [w, [$mul, n, tt, k, 3]], b: [[$ratio, n, t]]}
instances: {i: {t: 1, k: 1}}
`;
    expect(conditions1(text)).toEqual(["accepts.a[1].$mul[1]", "accepts.a[1].$mul[2]", "rules.ratio.$eq[0].$ratio[0]"]);
    // A factor read at the call is checked at the call: no condition.
    expect(conditions1(`contract: {${VARS}, accepts: {a: [w, n, [$mul, h, w]]}}`)).toEqual([]);
  });

  it("is undetermined with the under-determined part's variables free", () => {
    // spec/levels.md, L1, and levels/l1/undetermined_sum.
    const text = `
contract:
  for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}, z: {domain: int, witness: public}, v: {domain: int}}
  rules: {same: [$eq, z, h]}
  accepts: {a: [b, [$add, h, w]]}
  yields: {y: [v]}
`;
    expect(at1(text)).toEqual({ outcome: "undetermined", free: ["h", "v", "w", "z"] });
  });

  it("is beyond profile, needing latent, for an internal variable left unbound, before the under-determined part", () => {
    // conformance/levels/l1/undetermined_sum with z internal: h and w are free, but z, unbound, needs latent first.
    const text = `
contract:
  for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}, z: {domain: int}}
  rules: {same: [$eq, z, h]}
  accepts: {a: [b, [$add, h, w]]}
`;
    expect(at1(text)).toEqual({
      outcome: "beyond_profile",
      needs: { level: "L2", extensions: ["latent"] },
      at: "for_some.z",
    });
    // conformance/extensions/latent/bound_internal/: the rounds bind gh and gw, internal, so L1 solves it.
    const bound = `
contract:
  for_some: {b: {domain: int}, gh: {domain: int, ge: 1, witness: internal}, gw: {domain: int, ge: 1, witness: internal}}
  accepts: {t: [gh, [$mul, gh, gw], b]}
`;
    expect(at1(bound)).toMatchObject({ outcome: "solvable" });
  });

  it("is beyond L1 for a block of more than one equation, or an unknown that occurs more than once", () => {
    expect(at1(`contract: {${VARS}, accepts: {a: [n, [$add, h, w], [$sub, h, w]]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L2" },
    });
    expect(at1(`contract: {${VARS}, accepts: {a: [n, w, [$add, h, h]]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L2" },
    });
    expect(at1(`contract: {${VARS}, let: {s: [$mul, h, 2]}, accepts: {a: [n, w, [$add, s, h]]}}`)).toMatchObject({
      outcome: "beyond_profile",
    });
  });

  it("is beyond L1 when stuck on a term above it, before the under-determined part", () => {
    expect(at1(`contract: {${VARS}, accepts: {a: [n, [$max, h, w]]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L4" },
      at: "accepts.a[1]",
    });
  });

  it("gives every contract L0 solves the same determination", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const l0 = determine(r.system, L0);
        if (l0.outcome === "solvable") expect(determine(r.system, L1)).toEqual(l0);
      }),
      { numRuns: 300, seed: 11 },
    );
  });

  it("orders the defining equations by the reference determination: lowest level first, each from earlier rounds", async () => {
    await fc.assert(
      fc.property(arbL1CaseText, (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const d = determine(r.system, L1);
        fc.pre(d.outcome === "solvable");
        const bs = onlyCase(d.reference).bindings;
        const roundOf = new Map(bs.map((b) => [b.unknown, b.round]));
        const rounds = [...new Set(bs.map((b) => b.round))];
        // Rounds in order, by path within each, numbered without gaps from 1.
        bs.forEach((b, i) => {
          const prev = bs[i - 1];
          if (prev !== undefined) expect(prev.round < b.round || compareText(prev.at, b.at) < 0).toBe(true);
        });
        expect(rounds.filter((n) => n > 0)).toEqual(rounds.filter((n) => n > 0).map((_, i) => i + 1));
        for (const b of bs) {
          // Each equation reads, besides its unknown, only variables bound in earlier rounds.
          for (const v of equationReads(r.system, b.equation)) {
            if (v !== b.unknown) expect(roundOf.get(v) ?? Infinity).toBeLessThan(b.round);
          }
        }
        // Lowest level first: no variable that an inversion binds could L0's rounds bind from the variables before.
        const byL0 = (b: Binding) =>
          b.round === 0 || (b.equation.kind === "rule" && b.way.steps.length === 0 && aloneIn(b));
        for (const b of bs.filter((x) => !byL0(x))) {
          const before = new Set(bs.filter((x) => x.round < b.round).map((x) => x.unknown));
          const l0 = r.system.rules.some(
            (rule) =>
              rule.rel.rel === "$eq" &&
              [
                [rule.rel.lhs, rule.rel.rhs],
                [rule.rel.rhs, rule.rel.lhs],
              ].some(
                ([alone, other]) =>
                  alone?.kind === "var" &&
                  alone.name === b.unknown &&
                  [...readsVariables(r.system, other as Term)].every((v) => before.has(v)),
              ),
          );
          expect(l0).toBe(false);
        }
        // The written order of the rules changes nothing: path order decides.
        const reordered = tryResolve(reverseRules(text));
        expect(reordered && withoutSystem(determine(reordered.system, L1))).toEqual(withoutSystem(d));
      }),
      { numRuns: 300, seed: 13 },
    );
  });
});

/** Whether a rule binding has its variable alone on one side, as L0 binds. */
function aloneIn(b: Binding): boolean {
  const e = b.equation;
  return e.kind === "rule" && [e.lhs, e.rhs].some((t) => t.kind === "var" && t.name === b.unknown);
}

/** A determination without the opened system it is over, whose rules are in the order written. */
function withoutSystem(d: Determination) {
  return d.outcome === "solvable"
    ? { ...d, reference: { ...d.reference, cases: d.reference.cases.map((c) => ({ ...c, opened: undefined })) } }
    : d;
}

/** Resolves a case's text, or gives `undefined` when it is invalid. */
function tryResolve(text: string) {
  const read = readCase(text);
  if (!read.ok) return undefined;
  const r = resolveCase(read.tree);
  return r.ok ? r.resolved : undefined;
}

/** The text with the lines under `  rules:` in reverse order. */
function reverseRules(text: string): string {
  const lines = text.split("\n");
  const start = lines.indexOf("  rules:");
  if (start < 0) return text;
  let end = start + 1;
  while (lines[end]?.startsWith("    ")) end++;
  return [...lines.slice(0, start + 1), ...lines.slice(start + 1, end).reverse(), ...lines.slice(end)].join("\n");
}

const L2: Profile = { level: "L2", extensions: [] };

function at2(text: string) {
  return determine(resolvedCase(text).system, L2);
}

/** The bindings and blocks of a solvable contract at L2, as `round unknowns at…`, in round order. */
function steps2(text: string): string[] {
  const d = at2(text);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return [
    ...onlyCase(d.reference).bindings.map((b) => ({ round: b.round, text: `${b.round} ${b.unknown} ${b.at}` })),
    ...onlyCase(d.reference).blocks.map((k) => ({
      round: k.round,
      text: `${k.round} [${k.unknowns.join(" ")}] ${k.equations.map((e) => e.at).join(" ")}`,
    })),
  ]
    .sort((a, b) => a.round - b.round)
    .map((s) => s.text);
}

/** Each block of a solvable contract at L2: its unknowns, the binding time of its coefficients, and its condition. */
function blocks2(text: string): string[] {
  const d = at2(text);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return onlyCase(d.reference).blocks.map((k) => `${k.unknowns.join(" ")} ${k.time}${k.condition ? " condition" : ""}`);
}

describe("determine at L2", () => {
  it("solves blocks after a round of inversion binds nothing, then runs L0's rounds again", () => {
    // levels/l2/blocks/, without its parameter.
    const text = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}, s: {domain: rat}, t: {domain: rat}}
  rules: {sum: [$eq, n, [$add, h, w]]}
  accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, h, w], [$add, h, w]], p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, t]]}
`;
    expect(steps2(text)).toEqual([
      "1 [h w] accepts.a[0] accepts.a[1]",
      "2 n rules.sum",
      "3 [s t] accepts.p[0] accepts.p[1]",
    ]);
    const d = at2(text);
    expect(d.outcome === "solvable" && onlyCase(d.reference).checks).toEqual(["accepts.a[2]"]);
  });

  it("takes the first basis in path order: an equation that adds no rank is a check", () => {
    // spec/levels.md, L2: the basis is a₀ and a₂; a₁ adds no rank.
    expect(steps2(`contract: {${VARS}, accepts: {a: [n, [$add, h, w], [$add, h, w], [$sub, h, w]]}}`)).toEqual([
      "0 n accepts.a[0]",
      "1 [h w] accepts.a[1] accepts.a[3]",
    ]);
    // Rank over the coefficients as symbols: 2(h + w) adds none to h + w, whatever its form.
    expect(
      steps2(`contract: {${VARS}, accepts: {a: [n, [$add, h, w], [$mul, 2, [$add, w, h]], [$sub, [$mul, n, h], w]]}}`),
    ).toEqual(["0 n accepts.a[0]", "1 [h w] accepts.a[1] accepts.a[3]"]);
  });

  it("solves an unknown that occurs more than once as a block of one, and binds every block that reads only its own", () => {
    expect(
      steps2(
        `contract: {${VARS}, accepts: {a: [[$add, h, h, 1], [$add, [$mul, 2, w], [$ratio, w, n]], [$add, n, 1]]}}`,
      ),
    ).toEqual(["1 n accepts.a[2]", "2 [h] accepts.a[0]", "2 [w] accepts.a[1]"]);
  });

  it("binds a block that reads another block's unknowns in a later round", () => {
    // a₂ and a₃ read h, which the first block binds: their block waits a round, and n reads both blocks' unknowns.
    const text = `contract: {for_some: {h: {domain: rat}, w: {domain: rat}, z: {domain: rat}, v: {domain: rat}}, accepts: {a: [[$add, h, w], [$sub, h, w], [$add, z, v, h], [$sub, z, v]]}}`;
    expect(steps2(text)).toEqual(["1 [h w] accepts.a[0] accepts.a[1]", "2 [v z] accepts.a[2] accepts.a[3]"]);
  });

  it("decides a block's determinacy at the stage of its determinant, as a rational function", () => {
    const PARAMS = "params: {k: {domain: int}}";
    const K = "\ninstances: {i: {k: 1}}";
    // Constant coefficients: always nonsingular.
    expect(blocks2(`contract: {${VARS}, accepts: {a: [n, [$add, h, w], [$sub, h, w]]}}`)).toEqual(["h w constant"]);
    // A determinant over a parameter: a block condition.
    expect(
      blocks2(`contract: {${PARAMS}, ${VARS}, accepts: {a: [n, [$add, h, [$mul, k, w]], [$sub, h, w]]}}${K}`),
    ).toEqual(["h w parameter condition"]);
    // Coefficients over a parameter, but a determinant of 1.
    expect(
      blocks2(
        `contract: {${PARAMS}, ${VARS}, accepts: {a: [n, [$add, h, [$mul, k, w]], [$add, h, [$mul, [$add, k, 1], w]]]}}${K}`,
      ),
    ).toEqual(["h w constant"]);
    // conformance/levels/l2/cancelled_call_term: [$add, k, [$sub, n, n]] is k, so its determinant, -1 - k, is decided at instantiate.
    expect(
      blocks2(
        `contract: {${PARAMS}, ${VARS}, accepts: {a: [n, [$add, h, [$mul, [$add, k, [$sub, n, n]], w]], [$sub, h, w]]}}${K}`,
      ),
    ).toEqual(["h w parameter condition"]);
    // In lowest terms: [$ratio, [$mul, k, n], n] is k, and [$ratio, k, n] is never 0, whatever n.
    expect(
      blocks2(
        `contract: {${PARAMS}, ${VARS}, accepts: {a: [n, [$add, h, [$mul, [$ratio, [$mul, k, n], n], w]], [$sub, h, w]]}}${K}`,
      ),
    ).toEqual(["h w parameter condition"]);
    expect(
      blocks2(
        `contract: {${PARAMS}, ${VARS}, accepts: {a: [n, [$add, h, [$mul, [$ratio, k, n], w]], [$add, h, [$mul, [$ratio, [$add, k, n], n], w]]]}}${K}`,
      ),
    ).toEqual(["h w constant"]);
    // conformance/levels/l2/call_time_denominator: k/n is singular where k is 0, decided at instantiate.
    expect(
      blocks2(
        `contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, n: {domain: rat}}, accepts: {a: [n, [$add, [$mul, [$ratio, k, n], h], [$mul, 0, h], 1]]}}${K}`,
      ),
    ).toEqual(["h parameter condition"]);
    // A determinant over a bound variable: checked at the call.
    expect(blocks2(`contract: {${VARS}, accepts: {a: [n, [$add, h, [$mul, n, w]], [$sub, h, w]]}}`)).toEqual([
      "h w call",
    ]);
  });

  it("takes a term that reads only constants as its value, not a symbol", () => {
    // conformance/levels/l2/constant_term/: [$max, 1, 2] is 2, so a₁ adds no rank.
    expect(
      at2(
        `contract: {for_some: {h: {domain: rat}, w: {domain: rat}}, accepts: {a: [[$add, h, [$mul, [$max, 1, 2], w]], [$add, h, [$mul, 2, w]]]}}`,
      ),
    ).toEqual({ outcome: "undetermined", free: ["h", "w"] });
  });

  it("binds a block only when its equations read, where the variables occur, only its own", () => {
    // conformance/levels/l2/zero_coefficient_cycle: a₂ reads h, whose coefficient is 0, so neither equation binds.
    expect(
      at2(
        `contract: {params: {k: {domain: int}}, ${VARS}, accepts: {a: [n, [$add, h, [$mul, k, w]], [$add, w, [$mul, 0, h], 1]]}}\ninstances: {i: {k: 1}}`,
      ),
    ).toEqual({
      outcome: "beyond_profile",
      needs: { level: "L2", extensions: ["monomial"] },
      at: "for_some.h",
    });
  });

  it("is undetermined with the under-determined part of the first basis and the equations that are not affine", () => {
    // conformance/levels/l2/rank/: the basis is a₀ and a₂, in three unknowns.
    const rank = `contract: {for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}}, accepts: {a: [[$add, h, w, z], [$mul, 2, [$add, h, w, z]], [$sub, h, w]]}}`;
    expect(at2(rank)).toEqual({ outcome: "undetermined", free: ["h", "w", "z"] });
    // A coefficient of zero is no edge: w occurs, but h + w − w doesn't read it.
    expect(at2(`contract: {${VARS}, accepts: {a: [n, [$sub, [$add, h, w], w]]}}`)).toEqual({
      outcome: "undetermined",
      free: ["w"],
    });
    // A block binds what it can, and n, which nothing reads, public as marked, is left free.
    const marked = "for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat, witness: public}}";
    expect(at2(`contract: {${marked}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}`)).toEqual({
      outcome: "undetermined",
      free: ["n"],
    });
  });

  it("is beyond L2, needing monomial, for a product of unknowns with no under-determined part", () => {
    // conformance/levels/l2/product_of_unknowns.
    expect(at2(`contract: {${VARS}, accepts: {a: [n, [$mul, h, w], [$add, h, w]]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L2", extensions: ["monomial"] },
      at: "for_some.h",
    });
  });

  it("is beyond L2 when stuck on a term above it, before blocks are counted, at the first stuck equation", () => {
    expect(at2(`contract: {${VARS}, accepts: {a: [n, [$add, h, w], [$sub, h, [$div, w, 2]]]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L3" },
      at: "accepts.a[2]",
    });
  });

  it("gives every contract L1 solves the same determination", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText, arbL2CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const l1 = determine(r.system, L1);
        fc.pre(l1.outcome === "solvable");
        expect(determine(r.system, L2)).toEqual(l1);
      }),
      { numRuns: 300 },
    );
  });

  it("orders blocks by round, reads only its own and what earlier rounds bind, and doesn't depend on the rules' written order", async () => {
    await fc.assert(
      fc.property(arbL2CaseText, (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const d = determine(r.system, L2);
        fc.pre(d.outcome === "solvable");
        const roundOf = new Map<string, number>(onlyCase(d.reference).bindings.map((b) => [b.unknown, b.round]));
        for (const k of onlyCase(d.reference).blocks) for (const v of k.unknowns) roundOf.set(v, k.round);
        for (const v of r.system.variables) expect(roundOf.has(v.name)).toBe(true);
        onlyCase(d.reference).blocks.forEach((k, i) => {
          const prev = onlyCase(d.reference).blocks[i - 1];
          if (prev !== undefined)
            expect(prev.round < k.round || compareText(firstPath(prev), firstPath(k)) < 0).toBe(true);
          expect(k.equations.length).toBe(k.unknowns.length);
          for (const e of k.equations) {
            // A block's equations read, of its scope, only its unknowns, and besides, only what earlier rounds bind.
            for (const v of equationReads(r.system, e)) {
              if (k.scope.includes(v)) expect(k.unknowns).toContain(v);
              else expect(roundOf.get(v) ?? Infinity).toBeLessThan(k.round);
            }
          }
        });
        const reordered = tryResolve(reverseRules(text));
        expect(reordered && withoutSystem(determine(reordered.system, L2))).toEqual(withoutSystem(d));
      }),
      { numRuns: 300 },
    );
  });
});

const L3: Profile = { level: "L3", extensions: [] };

/** The bindings and blocks of a solvable contract at L3, as `round unknowns at…`, in round order. */
function steps3(text: string): string[] {
  const d = determine(resolvedCase(text).system, L3);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d.outcome === "beyond_profile" ? d.needs : d));
  return [
    ...onlyCase(d.reference).bindings.map((b) => ({ round: b.round, text: `${b.round} ${b.unknown} ${b.at}` })),
    ...onlyCase(d.reference).blocks.map((k) => ({
      round: k.round,
      text: `${k.round} [${k.unknowns.join(", ")}] ${k.equations.map((e) => e.at).join(" ")}`,
    })),
  ]
    .sort((a, b) => a.round - b.round)
    .map((s) => s.text);
}

describe("determine at L3", () => {
  it("solves a division's quotient and remainder, then its dividend's variable by its defining equation", () => {
    // spec/levels.md, L3: a round of inversion binds the quotient and the remainder, and L0's binds h.
    expect(steps3("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 32], [$mod, h, 32]]}}")).toEqual([
      "1 quotient accepts.a[0] accepts.a[0]",
      "1 remainder accepts.a[0] accepts.a[1]",
      "2 h accepts.a[0].$div[0]",
    ]);
  });

  it("binds a division with its dividend, at every level, and checks its defining equation", () => {
    const text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, [$div, h, 32]]}}";
    for (const level of ["L0", "L3"] as const) {
      const d = determine(resolvedCase(text).system, { level, extensions: [] });
      expect(d.outcome === "solvable" && [onlyCase(d.reference).forward, onlyCase(d.reference).checks]).toEqual([
        ["accepts.a[1]"],
        ["accepts.a[1]", "accepts.a[1].$div[0]"],
      ]);
    }
  });

  it("solves the variables first, and binds a quotient only by inversion or in a block, never by L0's rounds", () => {
    // conformance/levels/l3/division_ranges/: half has the quotient alone on one side, but it binds it in the round of
    // inversion, with the other parts; then L0 binds h, and inversion g.
    const text = `
contract:
  for_some: {h: {domain: int}, r: {domain: rat}, g: {domain: int}}
  rules: {half: [$eq, [$div, h, 4], r]}
  accepts: {a: [[$mul, 2, r], [$mod, h, 4]], c: [[$ceil, [$ratio, g, 2]], [$add, [$mod, [$neg, [$ratio, g, 2]], 1], 1]]}
`;
    expect(steps3(text)).toEqual([
      "1 r accepts.a[0]",
      "2 remainder accepts.a[1] accepts.a[1]",
      "2 quotient accepts.c[0] accepts.c[0]",
      "2 remainder accepts.c[0] accepts.c[1]",
      "2 quotient accepts.a[1] rules.half",
      "3 h accepts.a[1].$mod[0]",
      "4 g accepts.c[0].$ceil[0]",
    ]);
  });

  it("solves a variable and its quotient in one block, the variable first among its unknowns", () => {
    // conformance/levels/l3/quotient_block/.
    const text = `contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, [$div, h, 4], [$mul, 2, h]], [$add, [$div, h, 4], h], [$mod, h, 4]]}}`;
    expect(steps3(text)).toEqual([
      "1 remainder accepts.a[0].$add[0] accepts.a[2]",
      "2 [h, quotient accepts.a[0].$add[0]] accepts.a[0] accepts.a[0].$add[0].$div[0]",
    ]);
  });

  it("solves a quotient from its defining equation, with the divisor nonzero a determinacy condition", () => {
    const text = `
contract:
  params: {t: {domain: int}}
  for_some: {h: {domain: int}}
  accepts: {a: [[$mod, h, t], [$add, h, [$mod, h, t]]]}
instances: {i: {t: 4}}
`;
    const d = determine(resolvedCase(text).system, L3);
    expect(steps3(text)).toEqual([
      "1 remainder accepts.a[0] accepts.a[0]",
      "2 h accepts.a[1]",
      "3 quotient accepts.a[0] accepts.a[0].$mod[0]",
    ]);
    expect(d.outcome === "solvable" && d.reference.conditions.map((c) => c.at)).toEqual(["accepts.a[0].$mod[1]"]);
  });

  it("is beyond L3, needing propagate, when the under-determined part holds a quotient or a remainder", () => {
    // conformance/levels/l3/quotient_alone/, and a division in a yield alone, which is undetermined below L3.
    const stride = resolvedCase(
      "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$div, h, 32], w]}}",
    ).system;
    expect(determine(stride, L3)).toMatchObject({ outcome: "beyond_profile", needs: { extensions: ["propagate"] } });
    expect(determine(stride, L2)).toMatchObject({ outcome: "beyond_profile", needs: { level: "L3" } });
    const row = resolvedCase(
      "contract: {for_some: {n: {domain: int}, h: {domain: int}}, accepts: {a: [n]}, yields: {y: [[$div, h, 32]]}}",
    ).system;
    expect(determine(row, L3)).toMatchObject({ outcome: "beyond_profile", needs: { extensions: ["propagate"] } });
    expect(determine(row, L2)).toEqual({ outcome: "undetermined", free: ["h"] });
  });

  it("is undetermined with only variables free, and beyond L3 when stuck on a term above it", () => {
    const free = resolvedCase(
      "contract: {for_some: {h: {domain: int}, w: {domain: int}, u: {domain: int}}, accepts: {a: [[$add, h, w], u]}, yields: {y: [[$div, u, 2]]}}",
    ).system;
    expect(determine(free, L3)).toEqual({ outcome: "undetermined", free: ["h", "w"] });
    const stuck = resolvedCase(
      "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, [$max, h, 1], 4], [$mod, [$max, h, 1], 4]]}}",
    ).system;
    expect(determine(stuck, L3)).toEqual({
      outcome: "beyond_profile",
      needs: { level: "L4", extensions: [] },
      at: "accepts.a[0].$div[0]",
    });
  });

  it("gives every contract L2 solves the same determination, and solves more", async () => {
    let more = 0;
    await fc.assert(
      fc.property(fc.oneof(arbL2CaseText, arbL1CaseText, arbCaseText, arbL3CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const l2 = determine(r.system, L2);
        const l3 = determine(r.system, L3);
        if (l2.outcome === "solvable") expect(withoutSystem(l3)).toEqual(withoutSystem(l2));
        else if (l3.outcome === "solvable") more++;
      }),
      { numRuns: 300 },
    );
    expect(more).toBeGreaterThan(0);
  });

  it("binds each unknown from earlier rounds, a division with its dividend, and orders its results", async () => {
    await fc.assert(
      fc.property(arbL3CaseText, (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const d = determine(r.system, L3);
        fc.pre(d.outcome === "solvable");
        const { opened, bindings, blocks, forward } = onlyCase(d.reference);
        const roundOf = new Map<string, number>(bindings.map((b) => [b.unknown, b.round]));
        for (const k of blocks) for (const v of k.unknowns) roundOf.set(v, k.round);
        // A division bound with its dividend takes the round of the last unknown its dividend reads.
        for (let grew = true; grew; ) {
          grew = false;
          for (const k of opened.divisions) {
            if (!forward.includes(k.at) || roundOf.has(k.quotient)) continue;
            const reads = [...readsVariables(opened, k.dividend)].map((v) => roundOf.get(v));
            if (reads.some((n) => n === undefined)) continue;
            const n = Math.max(0, ...(reads as number[]));
            roundOf.set(k.quotient, n);
            roundOf.set(k.remainder, n);
            grew = true;
          }
        }
        // Every unknown is bound once, by a binding, a block or its dividend.
        for (const v of r.system.variables) expect(roundOf.has(v.name), v.name).toBe(true);
        for (const k of opened.divisions) expect(roundOf.has(k.quotient) && roundOf.has(k.remainder)).toBe(true);
        // Each binding's equation reads, besides its unknown, only unknowns bound in earlier rounds.
        for (const b of bindings) {
          for (const v of equationReads(opened, b.equation)) {
            if (v !== b.unknown) expect(roundOf.get(v) ?? Infinity, `${b.unknown} reads ${v}`).toBeLessThan(b.round);
          }
        }
        for (const k of blocks) {
          expect(k.unknowns).toEqual([...k.unknowns].sort(compareUnknowns));
          for (const e of k.equations) {
            for (const v of equationReads(opened, e)) {
              if (!k.unknowns.includes(v)) expect(roundOf.get(v) ?? Infinity).toBeLessThan(k.round);
            }
          }
        }
        // The checks are every equation that defines nothing.
        const defining = new Set([
          ...bindings.map((b) => b.at),
          ...blocks.flatMap((k) => k.equations.map((e) => e.at)),
        ]);
        const all = [...equations(opened), ...opened.divisions.map((k) => ({ at: k.equation }))].map((e) => e.at);
        expect(onlyCase(d.reference).checks).toEqual(all.filter((at) => !defining.has(at)).sort(compareText));
      }),
      { numRuns: 300 },
    );
  });
});

const L4: Profile = { level: "L4", extensions: [] };

/** A case as text: its guards, as its `when` writes them, then each binding and block as `round unknowns at`. */
function caseText(c: DeterminedCase): string {
  const steps = [
    ...c.bindings.map((b) => ({ round: b.round, text: `${b.round} ${b.unknown} ${b.at}` })),
    ...c.blocks.map((k) => ({ round: k.round, text: `${k.round} [${k.unknowns.join(" ")}] ${firstPath(k)}` })),
  ].sort((a, b) => a.round - b.round);
  return [c.guards.map((g) => printRel(g.rel)).join(" "), ...steps.map((x) => x.text)].join(" | ");
}

function cases4(text: string): string[] {
  const d = determine(resolvedCase(text).system, L4);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return d.reference.cases.map(caseText);
}

/** The dim of a one-dim contract, as resolve gives it. */
function dimOf(text: string): Term {
  return resolvedCase(text).system.accepts[0]?.dims[0] as Term;
}

describe("pieces", () => {
  it("gives each piecewise term's pieces in case order, with their guards, a tie to the first argument", () => {
    const show = (dim: string) =>
      pieces(dimOf(`contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [${dim}]}}`)).map(
        (p) => `${printTerm(p.term)} where ${p.guards.map(printRel).join(" ")}`,
      );
    expect(show("[$abs, [$sub, w, 4]]")).toEqual([
      "[$sub, w, 4] where [$ge, [$sub, w, 4], 0]",
      "[$neg, [$sub, w, 4]] where [$lt, [$sub, w, 4], 0]",
    ]);
    expect(show("[$min, h, w, 3]")).toEqual([
      "h where [$le, h, w] [$le, h, 3]",
      "w where [$lt, w, h] [$le, w, 3]",
      "3 where [$lt, 3, h] [$lt, 3, w]",
    ]);
    expect(show("[$max, h, w]")).toEqual(["h where [$ge, h, w]", "w where [$gt, w, h]"]);
    expect(show("[$if, [$lt, h, 2], w, 1]")).toEqual(["w where [$lt, h, 2]", "1 where [$ge, h, 2]"]);
    expect(show("[$add, h, w]")).toEqual([]);
  });

  it("replaces a piecewise term by a piece, at its path, and keeps every other node's", () => {
    const dim = dimOf("contract: {for_some: {w: {domain: int}}, accepts: {x: [[$add, [$abs, [$sub, w, 4]], 1]]}}");
    const abs = dim.kind === "op" ? (dim.args[0] as Term) : dim;
    const neg = pieces(abs)[1]?.term as Term;
    const replaced = replaceTerm(dim, abs.at, neg);
    expect(printTerm(replaced)).toBe("[$add, [$neg, [$sub, w, 4]], 1]");
    expect(replaced.kind === "op" && replaced.args.map((a) => a.at)).toEqual([abs.at, "accepts.x[0].$add[1]"]);
    // The negation piece is no piecewise term: replacing again changes nothing.
    expect(printTerm(replaceTerm(replaced, abs.at, pieces(abs)[0]?.term as Term))).toBe(printTerm(replaced));
  });
});

describe("determine at L4", () => {
  it("splits an abs into two cases, each solved by inversion (spec/levels.md, L4)", () => {
    const text = "contract: {for_some: {w: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$sub, w, 4]]]}}";
    expect(cases4(text)).toEqual([
      "[$ge, [$sub, w, 4], 0] | 1 w accepts.x[0]",
      "[$lt, [$sub, w, 4], 0] | 1 w accepts.x[0]",
    ]);
    const d = determine(resolvedCase(text).system, L4);
    expect(d.outcome === "solvable" && d.reference.cases.map((c) => c.choices)).toEqual([
      [{ term: "accepts.x[0]", piece: 0 }],
      [{ term: "accepts.x[0]", piece: 1 }],
    ]);
  });

  it("is beyond profile below L4, which alone splits", () => {
    const text = "contract: {for_some: {w: {domain: int, ge: 1}}, accepts: {x: [[$abs, [$sub, w, 4]]]}}";
    expect(determine(resolvedCase(text).system, L3)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L4" },
    });
  });

  it("solves lowest level first: a piecewise term over bound values is evaluated forward, and one is split only when stuck", () => {
    expect(cases4("contract: {for_some: {h: {domain: int}}, accepts: {x: [h, [$max, h, 1]]}}")).toEqual([
      " | 0 h accepts.x[0]",
    ]);
    // conformance/levels/l4/inversion_before_split/: h by inversion first, then the max, which reads only w.
    const lowest = `contract: {for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}, accepts: {x: [[$add, h, 1], [$max, [$mul, 2, w], [$add, w, h]]]}}`;
    expect(cases4(lowest)).toEqual([
      "[$ge, [$mul, 2, w], [$add, w, h]] | 1 h accepts.x[0] | 2 w accepts.x[1]",
      "[$gt, [$add, w, h], [$mul, 2, w]] | 1 h accepts.x[0] | 2 w accepts.x[1]",
    ]);
  });

  it("splits again when a case is stuck, the first term in path order first, and keeps the rounds' numbers going", () => {
    const text = `contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$abs, [$sub, h, 4]], [$abs, [$sub, w, 4]]]}}`;
    expect(cases4(text)).toEqual([
      "[$ge, [$sub, h, 4], 0] [$ge, [$sub, w, 4], 0] | 1 h accepts.a[0] | 2 w accepts.a[1]",
      "[$ge, [$sub, h, 4], 0] [$lt, [$sub, w, 4], 0] | 1 h accepts.a[0] | 2 w accepts.a[1]",
      "[$lt, [$sub, h, 4], 0] [$ge, [$sub, w, 4], 0] | 1 h accepts.a[0] | 2 w accepts.a[1]",
      "[$lt, [$sub, h, 4], 0] [$lt, [$sub, w, 4], 0] | 1 h accepts.a[0] | 2 w accepts.a[1]",
    ]);
  });

  it("splits an outer term before the one inside it, whose guards the outer piece's guard reads", () => {
    const text = `contract: {for_some: {h: {domain: int}}, accepts: {x: [[$abs, [$max, [$mul, 2, h], [$add, h, 3]]]]}}`;
    const d = determine(resolvedCase(text).system, L4);
    if (d.outcome !== "solvable") throw new Error(d.outcome);
    expect(d.reference.cases.map((c) => c.choices.map((x) => `${x.term} ${x.piece}`).join(", "))).toEqual([
      "accepts.x[0] 0, accepts.x[0].$abs[0] 0",
      "accepts.x[0] 0, accepts.x[0].$abs[0] 1",
      "accepts.x[0] 1, accepts.x[0].$abs[0] 0",
      "accepts.x[0] 1, accepts.x[0].$abs[0] 1",
    ]);
    // A guard is written as the split wrote it, and checked over its case's system, each split term its piece.
    const first = d.reference.cases[0];
    expect(first.guards.map((g) => printRel(g.rel))).toEqual([
      "[$ge, [$max, [$mul, 2, h], [$add, h, 3]], 0]",
      "[$ge, [$mul, 2, h], [$add, h, 3]]",
    ]);
    expect(first.guards.map((g) => printRel(g.check))).toEqual([
      "[$ge, [$mul, 2, h], 0]",
      "[$ge, [$mul, 2, h], [$add, h, 3]]",
    ]);
  });

  it("splits a term in an equality rule, and through a sym", () => {
    // conformance/levels/l4/abs_in_rule/: k by inversion, then n by L0's round where the abs is n, by inversion where it
    // is -n.
    const text = `contract: {for_some: {k: {domain: int}, n: {domain: int}}, rules: {r: [$eq, k, [$abs, n]]}, accepts: {x: [[$add, k, 5]]}}`;
    expect(cases4(text)).toEqual([
      "[$ge, n, 0] | 1 k accepts.x[0] | 2 n rules.r",
      "[$lt, n, 0] | 1 k accepts.x[0] | 2 n rules.r",
    ]);
    const sym = `contract: {for_some: {w: {domain: int}}, let: {m: [$max, [$mul, 2, w], [$add, w, 1]]}, accepts: {x: [[$add, m, 1]]}}`;
    expect(cases4(sym)).toEqual([
      "[$ge, [$mul, 2, w], [$add, w, 1]] | 1 w accepts.x[0]",
      "[$gt, [$add, w, 1], [$mul, 2, w]] | 1 w accepts.x[0]",
    ]);
  });

  it("drops a piece with a guard false of constants, and leaves a true one out of its guards", () => {
    // conformance/levels/l4/constant_guards/: the piece 1 is dropped, and 2 >= 1 is left out of the piece 2's guards.
    const text = `contract: {for_some: {v: {domain: int}}, accepts: {x: [[$add, v, [$max, 2, 1, v]]]}}`;
    expect(cases4(text)).toEqual(["[$ge, 2, v] | 1 v accepts.x[0]", "[$gt, v, 2] [$gt, v, 1] | 1 [v] accepts.x[0]"]);
  });

  it("makes no split where one piece is left: the term is that piece, with no choice and no guard", () => {
    // conformance/levels/l4/one_piece/: the if over 2 > 1 is its then piece.
    const text = `contract: {for_some: {h: {domain: int}}, accepts: {x: [[$if, [$gt, 1, 0], [$add, h, 1], [$mul, 2, h]]]}}`;
    const d = determine(resolvedCase(text).system, L4);
    if (d.outcome !== "solvable") throw new Error(d.outcome);
    expect(d.reference.cases.map((c) => [c.choices.length, c.guards.length, caseText(c)])).toEqual([
      [0, 0, " | 1 h accepts.x[0]"],
    ]);
    // The rounds go on through the piece, and a later term is split as the first.
    expect(cases4(`contract: {for_some: {h: {domain: int}}, accepts: {x: [[$add, [$abs, 3], [$abs, h]]]}}`)).toEqual([
      "[$ge, h, 0] | 1 h accepts.x[0]",
      "[$lt, h, 0] | 1 h accepts.x[0]",
    ]);
  });

  it("splits though internal variables are left under-determined: they never hold back a split", () => {
    // The abs binds w in each case, then g; j and k are left, which needs latent, at the first of them. Held back by
    // j and k, the split would leave g unbound, reported first.
    const text = `
contract:
  for_some:
    g: {domain: int, witness: internal}
    j: {domain: int, ge: 1, witness: internal}
    k: {domain: int, ge: 1, witness: internal}
    w: {domain: int}
  accepts: {x: [[$abs, [$sub, w, 4]]], y: [[$add, g, [$abs, [$sub, w, 4]]]], z: [[$mul, j, k]]}
`;
    expect(determine(resolvedCase(text).system, L4)).toEqual({
      outcome: "beyond_profile",
      needs: { level: "L4", extensions: ["latent"] },
      at: "for_some.j",
    });
  });

  it("decides the under-determined part before any split, and a case left with one is beyond profile, needing propagate", () => {
    const at = (text: string) => determine(resolvedCase(text).system, L4);
    // conformance/levels/max_of_unknowns and levels/l4/unread_variable.
    expect(at("contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$max, h, w]]}}")).toEqual({
      outcome: "undetermined",
      free: ["h", "w"],
    });
    expect(
      at("contract: {for_some: {h: {domain: int}, w: {domain: int, witness: public}}, accepts: {x: [[$abs, h]]}}"),
    ).toEqual({ outcome: "undetermined", free: ["w"] });
    // conformance/levels/l4/case_left_open/: where [$lt, h, 1], the max is 1, and reads nothing.
    expect(at("contract: {for_some: {h: {domain: int, ge: 1}}, accepts: {x: [[$max, h, 1]]}}")).toMatchObject({
      outcome: "beyond_profile",
      needs: { extensions: ["propagate"] },
    });
    // A case stuck on a power, above L4, is beyond profile, needing L5.
    expect(
      at("contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$abs, w], [$pow, h, 2]]}}"),
    ).toMatchObject({ outcome: "beyond_profile", needs: { level: "L5" } });
    // levels.md, What a level cuts: the split binds w in each case, and the power is a check.
    expect(
      cases4("contract: {for_some: {w: {domain: int}}, accepts: {x: [[$abs, [$sub, w, 4]], [$pow, w, 2]]}}"),
    ).toEqual(["[$ge, [$sub, w, 4], 0] | 1 w accepts.x[0]", "[$lt, [$sub, w, 4], 0] | 1 w accepts.x[0]"]);
  });

  it("publishes a condition made after a split with its case's guards as its when, once for each when", () => {
    // conformance/levels/l4/piecewise/: s != 0 to solve h where [$le, pad, 0], in both cases of the abs below it.
    const text = `
contract:
  params: {pad: {domain: int, ge: 0}, s: {domain: int}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}
  accepts: {x: [[$if, [$gt, pad, 0], [$add, h, [$mul, 2, pad]], [$mul, s, h]], [$abs, [$sub, w, 4]]]}
instances: {i: {pad: 0, s: 1}}
`;
    const d = determine(resolvedCase(text).system, L4);
    if (d.outcome !== "solvable") throw new Error(d.outcome);
    expect(d.reference.cases.length).toBe(4);
    expect(d.reference.conditions.map((c) => `${c.at} ${c.guards.map(printRel).join(" ")}`)).toEqual([
      "accepts.x[0].$if[2].$mul[0] [$le, pad, 0]",
    ]);
    // conformance/levels/l4/guarded_block/: a block condition in one case alone.
    const block = `
contract:
  params: {d: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}}
  accepts: {m: [n], a: [[$if, [$gt, n, 1], [$add, h, [$mul, [$ratio, 1, d], w]], [$add, h, w]], [$sub, h, w]]}
instances: {i: {d: 2}}
`;
    const b = determine(resolvedCase(block).system, L4);
    if (b.outcome !== "solvable") throw new Error(b.outcome);
    expect(b.reference.cases.map(caseText)).toEqual([
      "[$gt, n, 1] | 0 n accepts.m[0] | 1 [h w] accepts.a[0]",
      "[$le, n, 1] | 0 n accepts.m[0] | 1 [h w] accepts.a[0]",
    ]);
    expect(b.reference.blockConditions.map((k) => `${firstPath(k)} ${k.when.map(printRel).join(" ")}`)).toEqual([
      "accepts.a[0] [$gt, n, 1]",
    ]);
  });

  it("gives every contract L3 solves the determination L3 gives", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbL3CaseText, arbL2CaseText, arbL4CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const l3 = determine(r.system, L3);
        fc.pre(l3.outcome === "solvable");
        expect(determine(r.system, L4)).toEqual(l3);
      }),
      { numRuns: 300 },
    );
  });

  it("binds every unknown in each case from earlier rounds, and orders the cases as a tree, by their choices", async () => {
    await fc.assert(
      fc.property(arbL4CaseText, (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const d = determine(r.system, L4);
        fc.pre(d.outcome === "solvable");
        const cases = d.reference.cases;
        for (const c of cases) {
          const roundOf = new Map<string, number>(c.bindings.map((b) => [b.unknown, b.round]));
          for (const k of c.blocks) for (const v of k.unknowns) roundOf.set(v, k.round);
          for (const v of r.system.variables) expect(roundOf.has(v.name), v.name).toBe(true);
          for (const b of c.bindings) {
            for (const v of equationReads(c.opened, b.equation)) {
              if (v !== b.unknown && !v.includes(" ")) expect(roundOf.get(v) ?? Infinity).toBeLessThan(b.round);
            }
          }
          // Each split's term is a piecewise term of the system before it, and each guard comes from a split.
          const terms = new Set(c.choices.map((x) => x.term));
          for (const g of c.guards) expect(terms.has(g.term)).toBe(true);
          // A condition made after a split has its case's guards so far, a prefix of the case's.
          const when = c.guards.map((g) => printRel(g.rel));
          for (const b of c.bindings) {
            for (const q of b.conditions) expect(when.slice(0, q.guards.length)).toEqual(q.guards.map(printRel));
          }
        }
        // Case order: two cases agree up to the split where they part, which is one term, and there the earlier
        // case has the earlier piece.
        cases.forEach((c, i) => {
          const prev = cases[i - 1];
          if (prev === undefined) return;
          const k = prev.choices.findIndex((x, j) => c.choices[j]?.piece !== x.piece);
          expect(k).toBeGreaterThanOrEqual(0);
          expect(c.choices[k]?.term).toBe(prev.choices[k]?.term);
          expect((prev.choices[k]?.piece ?? 0) < (c.choices[k]?.piece ?? 0)).toBe(true);
        });
      }),
      { numRuns: 300 },
    );
  });
});

const L5: Profile = { level: "L5", extensions: [] };

function cases5(text: string): string[] {
  const d = determine(resolvedCase(text).system, L5);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return d.reference.cases.map(caseText);
}

/** The determinacy conditions of a solvable determination at L5, as `at membership`. */
function conditions5(text: string): string[] {
  const d = determine(resolvedCase(text).system, L5);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  const show = (m: object) => Object.entries(m).map(([k, v]) => `${k}: ${String(v)}`);
  return d.reference.conditions.map((c) => `${c.at} {${show(c.membership.data()).join(", ")}}`);
}

describe("determine at L5", () => {
  const POWERS = (h: string) =>
    `contract: {for_some: {h: ${h}, n: {domain: int}}, accepts: {a: [[$pow, h, 2], [$pow, 2, n]]}}`;

  it("inverts powers in L1's round, by a root and a log (spec/levels.md, L5)", () => {
    expect(cases5(POWERS("{domain: int, ge: 1}"))).toEqual([" | 1 h accepts.a[0] | 1 n accepts.a[1]"]);
    // Below L5, the rounds are stuck on the powers.
    expect(determine(resolvedCase(POWERS("{domain: int, ge: 1}")).system, L4)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L5" },
      at: "accepts.a[0]",
    });
  });

  it("never defines an unknown by a requirement that fails of a constant: an even root of no sign, a log of base 1", () => {
    // conformance/levels/l5/unsigned_square/: the exponent 2 fails {domain: int, mod: 2, rem: 1}.
    expect(determine(resolvedCase(POWERS("{domain: int}")).system, L5)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L5", extensions: ["monomial"] },
      at: "for_some.h",
    });
    const never = ["[$pow, 1, n]", "[$pow, -2, n]", "[$pow, 0, n]", "[$pow, n, 0]", "[$pow, n, n]"];
    for (const dim of never) {
      const text = `contract: {for_some: {n: {domain: int, ge: 1}}, accepts: {a: [${dim}]}}`;
      expect(determine(resolvedCase(text).system, L5).outcome, dim).toBe("beyond_profile");
    }
    // An odd root needs no sign; a constant base of 1/2 is positive and not 1.
    expect(cases5("contract: {for_some: {n: {domain: int}}, accepts: {a: [[$pow, n, 3]]}}")).toEqual([
      " | 1 n accepts.a[0]",
    ]);
    expect(cases5("contract: {for_some: {n: {domain: int}}, accepts: {a: [[$pow, [$ratio, 1, 2], n]]}}")).toEqual([
      " | 1 n accepts.a[0]",
    ]);
  });

  it("publishes a requirement over parameters as a determinacy condition, with its membership", () => {
    // conformance/levels/l5/parameter_powers/.
    const text = `
contract:
  params: {k: {domain: int}, c: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int}, n: {domain: int}}
  accepts: {x: [[$pow, h, k], [$pow, w, k], [$pow, c, n]]}
instances: {odd: {k: 3, c: 2}}
`;
    expect(conditions5(text)).toEqual([
      "accepts.x[0].$pow[1] {domain: int, ne: 0}",
      "accepts.x[1].$pow[1] {domain: int, mod: 2, rem: 1}",
      "accepts.x[2].$pow[0] {domain: rat, gt: 0, ne: 1}",
    ]);
    // A requirement read at the call is no condition: invoke checks it.
    expect(
      conditions5("contract: {for_some: {k: {domain: int}, w: {domain: int}}, accepts: {x: [k, [$pow, w, k]]}}"),
    ).toEqual([]);
  });

  it("takes a base's sign from a sym's declared membership, and inverts through the sym", () => {
    // conformance/levels/l5/roots/.
    const text = `contract: {for_some: {w: {domain: int}}, let: {s: {be: [$add, w, 1], domain: int, ge: 0}}, accepts: {x: [[$pow, s, 2]]}}`;
    expect(cases5(text)).toEqual([" | 1 w accepts.x[0]"]);
    const unsigned = `contract: {for_some: {w: {domain: int}}, let: {s: [$add, w, 1]}, accepts: {x: [[$pow, s, 2]]}}`;
    expect(determine(resolvedCase(unsigned).system, L5).outcome).toBe("beyond_profile");
  });

  it("splits a piecewise term and inverts a power in each case", () => {
    const text = "contract: {for_some: {h: {domain: int}}, accepts: {x: [[$abs, [$sub, [$pow, h, 3], 4]]]}}";
    expect(cases5(text)).toEqual([
      "[$ge, [$sub, [$pow, h, 3], 4], 0] | 1 h accepts.x[0]",
      "[$lt, [$sub, [$pow, h, 3], 4], 0] | 1 h accepts.x[0]",
    ]);
  });

  it("admits no inversion whose requirement fails of a constant, and binds every unknown from earlier rounds", async () => {
    await fc.assert(
      fc.property(arbL5CaseText, (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const d = determine(r.system, L5);
        fc.pre(d.outcome === "solvable");
        const operands = new Set<string>();
        for (const c of d.reference.cases) {
          const constants = new Evaluator(c.opened, CONSTANTS_ONLY);
          const roundOf = new Map<string, number>(c.bindings.map((b) => [b.unknown, b.round]));
          for (const k of c.blocks) for (const v of k.unknowns) roundOf.set(v, k.round);
          for (const b of c.bindings) {
            for (const v of equationReads(c.opened, b.equation)) {
              if (v !== b.unknown && !v.includes(" ")) expect(roundOf.get(v) ?? Infinity).toBeLessThan(b.round);
            }
            for (const step of b.way.steps) {
              for (const q of stepRequirements(step)) {
                operands.add(requirementAt(step, q));
                if (q.kind === "quotient") continue;
                const value = constants.term(step.node.args[q.index] as Term);
                if (value !== undefined) expect(requirementMembership(q).contains(value)).toBe(true);
              }
            }
          }
        }
        // Each condition is at the operand of a step of some case's binding.
        for (const q of d.reference.conditions) expect(operands.has(q.at)).toBe(true);
      }),
      { numRuns: 300 },
    );
  });
});

describe("determine with latent (spec/levels.md, latent)", () => {
  const LATENT: Profile = { level: "L5", extensions: ["latent"] };
  const latent = (text: string) => determine(resolvedCase(text).system, LATENT);
  const seals = (d: Determination) =>
    d.outcome === "solvable"
      ? d.reference.cases.map((c) =>
          c.sealed.map((s) => `${s.round} ${s.node.kind === "sym" ? s.node.name : `{term: ${s.node.at}}`} ${s.at}`),
        )
      : d;
  const existence = (d: Determination) =>
    d.outcome === "solvable"
      ? d.reference.existence.map((e) => {
          const m = Object.entries(e.requirement.membership.data()).map(([k, v]) => `${k}: ${String(v)}`);
          return `${e.requirement.at} ${e.time} {${m.join(", ")}}`;
        })
      : d;
  const G = "{domain: int, ge: 1, witness: internal}";

  it("seals one node a round, in the path order of the equations, and the rounds go on", () => {
    // conformance/extensions/latent/sealed_term/: the dim seals a term; the rule, then, a second.
    const text = `
contract:
  for_some: {b: {domain: int}, gh: {domain: rat, gt: 0, witness: internal}, gw: ${G}, gd: ${G}, ge: ${G}}
  rules: {half: [$eq, [$mul, gd, ge], [$ratio, b, 2]]}
  accepts: {t: [b, [$mul, gh, gw]]}
`;
    const d = latent(text);
    expect(seals(d)).toEqual([["1 {term: accepts.t[1]} accepts.t[1]", "2 {term: rules.half.$eq[0]} rules.half"]]);
    expect(existence(d)).toEqual([
      "accepts.t[1] call {domain: rat, gt: 0}",
      "rules.half.$eq[0] call {domain: int, ge: 1}",
    ]);
    if (d.outcome !== "solvable") throw new Error(d.outcome);
    expect(d.reference.cases[0]?.checks).toEqual([]);
  });

  it("binds through a sealed node: what reads it reads its value", () => {
    // tokens is sealed by t[0], and then t[1] defines b by inversion through it.
    const text = `
contract:
  for_some: {b: {domain: int}, gh: ${G}, gw: ${G}}
  let: {tokens: [$mul, gh, gw]}
  accepts: {t: [tokens, [$add, tokens, b]]}
`;
    const d = latent(text);
    expect(seals(d)).toEqual([["1 tokens accepts.t[0]"]]);
    if (d.outcome !== "solvable") throw new Error(d.outcome);
    expect(d.reference.cases[0]?.bindings.map((b) => `${b.round} ${b.unknown} ${b.at}`)).toEqual(["2 b accepts.t[1]"]);
  });

  it("places an existence condition over parameters among the implied rules, by its sealing side's binding time", () => {
    const text = `
contract:
  params: {n: {domain: rat}}
  for_some: {b: {domain: int}, gh: ${G}, gw: ${G}}
  let: {tokens: [$mul, gh, gw]}
  rules: {fit: [$eq, tokens, n]}
  accepts: {t: [b]}
instances: {six: {n: 6}}
`;
    expect(existence(latent(text))).toEqual(["let.tokens parameter {domain: int, ge: 1}"]);
  });

  it("finds a choice of an internal variable's value exposed other than through a sealed node: undetermined", () => {
    // conformance/extensions/latent/exposed_internal/: z reads gh directly, and h is never bound.
    const text = `
contract:
  for_some: {h: {domain: int}, gh: ${G}, gw: ${G}}
  let: {tokens: [$mul, gh, gw]}
  accepts: {t: [tokens]}
  yields: {z: [[$add, gh, h]]}
`;
    expect(latent(text)).toEqual({ outcome: "undetermined", free: ["gh", "h"] });
  });

  it("decides shared products with private variables, and no other sealed nodes over shared variables", () => {
    const shared = (c: string) => `
contract:
  for_some: {gh: ${G}, gw: ${G}, gd: ${G}}
  let: {a: [$mul, gh, gw], c: ${c}}
  accepts: {t: [a, c]}
`;
    expect(seals(latent(shared("[$mul, gh, gd]")))).toEqual([["1 a accepts.t[0]", "2 c accepts.t[1]"]]);
    // a has no private variable: c must be a multiple of a. Beyond profile at the first node in path order.
    expect(latent(shared("[$mul, gh, gw, gd]"))).toMatchObject({ outcome: "beyond_profile", at: "let.a" });
    // An affine node may share no variable.
    expect(latent(shared("[$add, gh, gd]"))).toMatchObject({ outcome: "beyond_profile", at: "let.a" });
  });

  it("splits first, and seals in each case after it", () => {
    // conformance/levels/l4/internal_split/.
    const text = `
contract:
  for_some: {w: {domain: int}, g: ${G}, k: ${G}}
  accepts: {x: [[$abs, [$sub, w, 4]]], y: [[$mul, g, k]]}
`;
    expect(seals(latent(text))).toEqual([
      ["2 {term: accepts.y[0]} accepts.y[0]"],
      ["2 {term: accepts.y[0]} accepts.y[0]"],
    ]);
    expect(existence(latent(text))).toEqual(["accepts.y[0] call {domain: int, ge: 1}"]);
  });

  it("solves a contract the level solves without latent the same way with it", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbL1CaseText, arbL2CaseText, arbL3CaseText, arbL4CaseText, arbL5CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const without = runResolved(r, L5);
        const d = without.determination as { outcome: string };
        fc.pre(d.outcome !== "beyond_profile");
        const { profile: _p, ...a } = without;
        const { profile: _q, ...b } = runResolved(r, LATENT);
        expect(writeYaml(b)).toEqual(writeYaml(a));
      }),
      { numRuns: 500 },
    );
  }, 120000);
});

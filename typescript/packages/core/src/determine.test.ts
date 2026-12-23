import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { type Binding, determine, equationReads } from "./determine.js";
import { compareText } from "./path.js";
import type { Profile } from "./profile.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { readsVariables, type Term } from "./system.js";
import { arbCaseText, arbL1CaseText } from "./testing/arbitraries.js";
import { resolvedCase } from "./testing/cases.js";

const L0: Profile = { level: "L0", extensions: [] };

function bindings(text: string): string[] {
  const d = determine(resolvedCase(text).system, L0);
  if (d.outcome !== "solvable") throw new Error(d.outcome);
  return d.reference.bindings.map((b) => `${b.round} ${b.variable} ${b.at}`);
}

describe("determine at L0", () => {
  it("reads directly in round 0, from the first dim in path order", () => {
    expect(bindings("contract: {for_some: {b: {domain: int}}, accepts: {x: [b], a: [b]}}")).toEqual([
      "0 b contract.accepts.a[0]",
    ]);
  });

  it("binds by equality rules in rounds, either side, through syms, first rule in path order", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: (* 2 n)}
  rules:
    wide: (= twice_n w)
    half: (= (+ b c) n)
    same: (= w (* 2 (+ b c)))
  accepts: {x: [b, c, (+ b c)]}
`;
    // spec/levels.md, L0: `same` reads only b and c, bound in round 0, so it binds w in round 1, before `wide`.
    expect(bindings(text)).toEqual([
      "0 b contract.accepts.x[0]",
      "0 c contract.accepts.x[1]",
      "1 n contract.rules.half",
      "1 w contract.rules.same",
    ]);
  });

  it("binds only from variables bound in earlier rounds", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}
  rules: {a_w: (= w (+ n 1)), b_n: (= n b)}
  accepts: {x: [b]}
`;
    expect(bindings(text)).toEqual(["0 b contract.accepts.x[0]", "1 n contract.rules.b_n", "2 w contract.rules.a_w"]);
  });

  it("evaluates operators and relations above L0 forward, over values bound", () => {
    const text = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}}
  let: {big: (max h w)}
  rules: {tall: (>= h w), half: (= n (div h 2)), even: (= 0 (mod w 2))}
  accepts: {x: [h, w, big, (^ w 2), (if (> h 4) (abs (- h w)) 1)]}
`;
    expect(bindings(text)).toEqual([
      "0 h contract.accepts.x[0]",
      "0 w contract.accepts.x[1]",
      "1 n contract.rules.half",
    ]);
  });

  it("is beyond L0 for an unknown it can't bind, stuck on a term above the level, and for a latent variable", () => {
    const sys = (t: string) => resolvedCase(t).system;
    const inversion = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ h 1)]}}"), L0);
    expect(inversion).toMatchObject({ outcome: "beyond_profile", needs: { level: "L1" }, at: "contract.for_some.h" });
    const stuck = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ 1 (abs h))]}}"), L0);
    expect(stuck).toMatchObject({ outcome: "beyond_profile", needs: { level: "L4" }, at: "contract.accepts.a[0]/1" });
    const nested = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}}
  let: {sq: (^ w 2)}
  rules: {r: (= h (abs sq))}
  accepts: {a: [h]}
`;
    expect(determine(sys(nested), L0)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L5" },
      at: "contract.let.sq",
    });
    const latent = determine(sys("contract: {for_some: {h: {domain: int, latent: true}}, accepts: {a: [h]}}"), L0);
    expect(latent).toMatchObject({ outcome: "beyond_profile", needs: { level: "L2", extensions: ["latent"] } });
  });

  it("checks every equation that binds nothing: dims, equality rules, and opened divisions' defining equations", () => {
    const text = `
contract:
  params: {t: {domain: int_ge_1}}
  for_some: {h: {domain: int}, w: {domain: int}}
  rules: {same: (= w h), fixed: (= t 4), two: (= (mod h 2) 0)}
  accepts: {x: [h, (+ h 1)]}
  yields: {y: [(ceil (/ w 2))]}
instances: {i: {t: 4}}
`;
    const d = determine(resolvedCase(text).system, L0);
    expect(d.outcome === "solvable" && d.reference.checks).toEqual([
      "contract.accepts.x[1]",
      "contract.rules.fixed",
      "contract.rules.two",
      "contract.rules.two/0/0",
      "contract.yields.y[0]/0",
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
  return d.reference.bindings.map((b) => `${b.round} ${b.variable} ${b.at}`);
}

function conditions1(text: string): string[] {
  const d = at1(text);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return d.reference.conditions.map((c) => c.at);
}

const VARS = "for_some: {h: {domain: rat}, w: {domain: rat}, n: {domain: rat}}";

describe("determine at L1", () => {
  it("inverts +, -, neg, * and /, either side of a rule, and through syms", () => {
    for (const dim of ["(+ 2 h)", "(- 2 h)", "(- h 2)", "(neg h)", "(* 3 h)", "(/ h 3)", "(/ 3 h)", "s"]) {
      const text = `contract: {for_some: {h: {domain: rat}}, let: {s: (+ h 1)}, accepts: {a: [${JSON.stringify(dim)}]}}`;
      expect(bindings1(text), dim).toEqual(["1 h contract.accepts.a[0]"]);
    }
    expect(bindings1(`contract: {for_some: {h: {domain: rat}}, rules: {r: (= 4 (* h 2))}, accepts: {a: [1]}}`)).toEqual(
      ["1 h contract.rules.r"],
    );
  });

  it("runs L0's rounds first, then one round of inversion, then L0's again, and numbers only rounds that bind", () => {
    // spec/levels.md, L1: b := a₀, then L0 binds x by twice, though a₁ comes first in path order.
    const text = `
contract:
  for_some: {b: {domain: int}, x: {domain: int}, y: {domain: int}, z: {domain: int}}
  rules: {twice: (= x (* 2 b)), after: (= z (+ y 1))}
  accepts: {a: [b, (+ x b), (* 3 y)]}
`;
    expect(bindings1(text)).toEqual([
      "0 b contract.accepts.a[0]",
      "1 x contract.rules.twice",
      "2 y contract.accepts.a[2]",
      "3 z contract.rules.after",
    ]);
    const d = at1(text);
    expect(d.outcome === "solvable" && d.reference.checks).toEqual(["contract.accepts.a[1]"]);
  });

  it("binds each variable from the first equation in path order that defines it", () => {
    expect(bindings1(`contract: {${VARS}, accepts: {b: [(+ h 1), w, n], a: [(* 2 h), (- w n)]}}`)).toEqual([
      "0 w contract.accepts.b[1]",
      "0 n contract.accepts.b[2]",
      "1 h contract.accepts.a[0]",
    ]);
  });

  it("never defines through a constant zero: an other factor, a numerator, or the value a quotient must take", () => {
    const beyond = (dims: string, rules = "{}") =>
      at1(`contract: {${VARS}, rules: ${rules}, accepts: {a: [w, n, ${dims}]}}`).outcome;
    expect(beyond("(* h 0)")).toBe("beyond_profile");
    expect(beyond("(* h (- w w))")).toBe("solvable"); // w is bound at the call: checked there
    expect(beyond("(/ 0 h)")).toBe("beyond_profile");
    expect(beyond("1", "{r: (= (/ 6 h) 0)}")).toBe("beyond_profile");
    expect(beyond("1", "{r: (= (+ (/ 6 h) 1) 1)}")).toBe("beyond_profile");
    expect(beyond("1", "{r: (= (+ (/ 6 h) 1) 2)}")).toBe("solvable");
    // A zero factor, then a later equation in path order that defines h.
    expect(bindings1(`contract: {${VARS}, accepts: {a: [w, n, (* h 0), (+ h 1)]}}`)).toContain(
      "1 h contract.accepts.a[3]",
    );
  });

  it("publishes each nonzero over parameters as a determinacy condition, by at, but not a divisor's own", () => {
    const text = `
contract:
  params: {t: {domain: int}, k: {domain: rat}}
  ${VARS}
  let: {tt: (* t 2)}
  rules: {ratio: (= (/ k h) w)}
  accepts: {a: [w, (* n tt k 3)], b: [(/ n t)]}
instances: {i: {t: 1, k: 1}}
`;
    expect(conditions1(text)).toEqual([
      "contract.accepts.a[1]/1",
      "contract.accepts.a[1]/2",
      "contract.rules.ratio/0/0",
    ]);
    // A factor read at the call is checked at the call: no condition.
    expect(conditions1(`contract: {${VARS}, accepts: {a: [w, n, (* h w)]}}`)).toEqual([]);
  });

  it("is undetermined with the under-determined part's variables free", () => {
    // spec/levels.md, L1, and l1/undetermined.yaml.
    const text = `
contract:
  for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}, z: {domain: int}, v: {domain: int}}
  rules: {same: (= z h)}
  accepts: {a: [b, (+ h w)]}
  yields: {y: [v]}
`;
    expect(at1(text)).toEqual({ outcome: "undetermined", free: ["h", "v", "w", "z"] });
  });

  it("is beyond L1 for a block of more than one equation, or an unknown that occurs more than once", () => {
    expect(at1(`contract: {${VARS}, accepts: {a: [n, (+ h w), (- h w)]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L2" },
    });
    expect(at1(`contract: {${VARS}, accepts: {a: [n, w, (+ h h)]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L2" },
    });
    expect(at1(`contract: {${VARS}, let: {s: (* h 2)}, accepts: {a: [n, w, (+ s h)]}}`)).toMatchObject({
      outcome: "beyond_profile",
    });
  });

  it("is beyond L1 when stuck on a term above it, before the under-determined part", () => {
    expect(at1(`contract: {${VARS}, accepts: {a: [n, (max h w)]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L4" },
      at: "contract.accepts.a[1]",
    });
  });

  it("gives every contract L0 solves the same determination", () => {
    fc.assert(
      fc.property(fc.oneof(arbCaseText, arbL1CaseText), (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const l0 = determine(r.system, L0);
        if (l0.outcome === "solvable") expect(determine(r.system, L1)).toEqual(l0);
      }),
      { numRuns: 300, seed: 11 },
    );
  });

  it("orders the defining equations by the reference determination: lowest level first, each from earlier rounds", () => {
    fc.assert(
      fc.property(arbL1CaseText, (text) => {
        const r = tryResolve(text);
        fc.pre(r !== undefined);
        const d = determine(r.system, L1);
        fc.pre(d.outcome === "solvable");
        const bs = d.reference.bindings;
        const roundOf = new Map(bs.map((b) => [b.variable, b.round]));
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
            if (v !== b.variable) expect(roundOf.get(v) ?? Infinity).toBeLessThan(b.round);
          }
        }
        // Lowest level first: no variable that an inversion binds could L0's rounds bind from the variables before.
        const byL0 = (b: Binding) =>
          b.round === 0 || (b.equation.kind === "rule" && b.way.steps.length === 0 && aloneIn(b));
        for (const b of bs.filter((x) => !byL0(x))) {
          const before = new Set(bs.filter((x) => x.round < b.round).map((x) => x.variable));
          const l0 = r.system.rules.some(
            (rule) =>
              rule.rel.rel === "=" &&
              [
                [rule.rel.lhs, rule.rel.rhs],
                [rule.rel.rhs, rule.rel.lhs],
              ].some(
                ([alone, other]) =>
                  alone?.kind === "var" &&
                  alone.name === b.variable &&
                  [...readsVariables(r.system, other as Term)].every((v) => before.has(v)),
              ),
          );
          expect(l0).toBe(false);
        }
        // The written order of the rules changes nothing: path order decides.
        const reordered = tryResolve(reverseRules(text));
        expect(reordered && determine(reordered.system, L1)).toEqual(d);
      }),
      { numRuns: 300, seed: 13 },
    );
  });
});

/** Whether a rule binding has its variable alone on one side, as L0 binds. */
function aloneIn(b: Binding): boolean {
  const e = b.equation;
  return e.kind === "rule" && [e.lhs, e.rhs].some((t) => t.kind === "var" && t.name === b.variable);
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

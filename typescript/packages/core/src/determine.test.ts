import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { type Binding, determine, equationReads, firstPath } from "./determine.js";
import { compareText } from "./path.js";
import type { Profile } from "./profile.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { readsVariables, type Term } from "./system.js";
import { arbCaseText, arbL1CaseText, arbL2CaseText } from "./testing/arbitraries.js";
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

const L2: Profile = { level: "L2", extensions: [] };

function at2(text: string) {
  return determine(resolvedCase(text).system, L2);
}

/** The bindings and blocks of a solvable contract at L2, as `round unknowns at…`, in round order. */
function steps2(text: string): string[] {
  const d = at2(text);
  if (d.outcome !== "solvable") throw new Error(JSON.stringify(d));
  return [
    ...d.reference.bindings.map((b) => ({ round: b.round, text: `${b.round} ${b.variable} ${b.at}` })),
    ...d.reference.blocks.map((k) => ({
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
  return d.reference.blocks.map((k) => `${k.unknowns.join(" ")} ${k.time}${k.condition ? " condition" : ""}`);
}

describe("determine at L2", () => {
  it("solves blocks after a round of inversion binds nothing, then runs L0's rounds again", () => {
    // examples/blocks.yaml, without its parameter.
    const text = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}, s: {domain: rat}, t: {domain: rat}}
  rules: {sum: (= n (+ h w))}
  accepts: {a: [(+ h (* 2 w)), (- h w), (+ h w)], p: [(+ s (* (- n 5) t)), (- s t)]}
`;
    expect(steps2(text)).toEqual([
      "1 [h w] contract.accepts.a[0] contract.accepts.a[1]",
      "2 n contract.rules.sum",
      "3 [s t] contract.accepts.p[0] contract.accepts.p[1]",
    ]);
    const d = at2(text);
    expect(d.outcome === "solvable" && d.reference.checks).toEqual(["contract.accepts.a[2]"]);
  });

  it("takes the first basis in path order: an equation that adds no rank is a check", () => {
    // spec/levels.md, L2: the basis is a₀ and a₂; a₁ adds no rank.
    expect(steps2(`contract: {${VARS}, accepts: {a: [n, (+ h w), (+ h w), (- h w)]}}`)).toEqual([
      "0 n contract.accepts.a[0]",
      "1 [h w] contract.accepts.a[1] contract.accepts.a[3]",
    ]);
    // Rank over the coefficients as symbols: 2(h + w) adds none to h + w, whatever its form.
    expect(steps2(`contract: {${VARS}, accepts: {a: [n, (+ h w), (* 2 (+ w h)), (- (* n h) w)]}}`)).toEqual([
      "0 n contract.accepts.a[0]",
      "1 [h w] contract.accepts.a[1] contract.accepts.a[3]",
    ]);
  });

  it("solves an unknown that occurs more than once as a block of one, and binds every block that reads only its own", () => {
    expect(steps2(`contract: {${VARS}, accepts: {a: [(+ h h 1), (+ (* 2 w) (/ w n)), (+ n 1)]}}`)).toEqual([
      "1 n contract.accepts.a[2]",
      "2 [h] contract.accepts.a[0]",
      "2 [w] contract.accepts.a[1]",
    ]);
  });

  it("binds a block that reads another block's unknowns in a later round", () => {
    // a₂ and a₃ read h, which the first block binds: their block waits a round, and n reads both blocks' unknowns.
    const text = `contract: {for_some: {h: {domain: rat}, w: {domain: rat}, z: {domain: rat}, v: {domain: rat}}, accepts: {a: [(+ h w), (- h w), (+ z v h), (- z v)]}}`;
    expect(steps2(text)).toEqual([
      "1 [h w] contract.accepts.a[0] contract.accepts.a[1]",
      "2 [v z] contract.accepts.a[2] contract.accepts.a[3]",
    ]);
  });

  it("decides a block's determinacy at the stage of its determinant, as a rational function", () => {
    const PARAMS = "params: {k: {domain: int}}";
    const K = "\ninstances: {i: {k: 1}}";
    // Constant coefficients: always nonsingular.
    expect(blocks2(`contract: {${VARS}, accepts: {a: [n, (+ h w), (- h w)]}}`)).toEqual(["h w constant"]);
    // A determinant over a parameter: a block condition.
    expect(blocks2(`contract: {${PARAMS}, ${VARS}, accepts: {a: [n, (+ h (* k w)), (- h w)]}}${K}`)).toEqual([
      "h w parameter condition",
    ]);
    // Coefficients over a parameter, but a determinant of 1.
    expect(
      blocks2(`contract: {${PARAMS}, ${VARS}, accepts: {a: [n, (+ h (* k w)), (+ h (* (+ k 1) w))]}}${K}`),
    ).toEqual(["h w constant"]);
    // conformance/l2/stage.yaml: (+ k (- n n)) is k, so its determinant, -1 - k, is decided at instantiate.
    expect(
      blocks2(`contract: {${PARAMS}, ${VARS}, accepts: {a: [n, (+ h (* (+ k (- n n)) w)), (- h w)]}}${K}`),
    ).toEqual(["h w parameter condition"]);
    // In lowest terms: (/ (* k n) n) is k, and (/ k n) is never 0, whatever n.
    expect(
      blocks2(`contract: {${PARAMS}, ${VARS}, accepts: {a: [n, (+ h (* (/ (* k n) n) w)), (- h w)]}}${K}`),
    ).toEqual(["h w parameter condition"]);
    expect(
      blocks2(`contract: {${PARAMS}, ${VARS}, accepts: {a: [n, (+ h (* (/ k n) w)), (+ h (* (/ (+ k n) n) w))]}}${K}`),
    ).toEqual(["h w constant"]);
    // conformance/l2/denominator.yaml: k/n is singular where k is 0, decided at instantiate.
    expect(
      blocks2(
        `contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, n: {domain: rat}}, accepts: {a: [n, (+ (* (/ k n) h) (* 0 h) 1)]}}${K}`,
      ),
    ).toEqual(["h parameter condition"]);
    // A determinant over a bound variable: checked at the call.
    expect(blocks2(`contract: {${VARS}, accepts: {a: [n, (+ h (* n w)), (- h w)]}}`)).toEqual(["h w call"]);
  });

  it("takes a term that reads only constants as its value, not a symbol", () => {
    // conformance/l2/constant-term.yaml: (max 1 2) is 2, so a₁ adds no rank.
    expect(
      at2(
        `contract: {for_some: {h: {domain: rat}, w: {domain: rat}}, accepts: {a: [(+ h (* (max 1 2) w)), (+ h (* 2 w))]}}`,
      ),
    ).toEqual({ outcome: "undetermined", free: ["h", "w"] });
  });

  it("binds a block only when its equations read, where the variables occur, only its own", () => {
    // conformance/l2/reads.yaml: a₂ reads h, whose coefficient is 0, so neither equation binds.
    expect(
      at2(
        `contract: {params: {k: {domain: int}}, ${VARS}, accepts: {a: [n, (+ h (* k w)), (+ w (* 0 h) 1)]}}\ninstances: {i: {k: 1}}`,
      ),
    ).toEqual({
      outcome: "beyond_profile",
      needs: { level: "L2", extensions: ["monomial"] },
      at: "contract.for_some.h",
    });
  });

  it("is undetermined with the under-determined part of the first basis and the equations that are not affine", () => {
    // conformance/l2/rank.yaml: the basis is a₀ and a₂, in three unknowns.
    const rank = `contract: {for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}}, accepts: {a: [(+ h w z), (* 2 (+ h w z)), (- h w)]}}`;
    expect(at2(rank)).toEqual({ outcome: "undetermined", free: ["h", "w", "z"] });
    // A coefficient of zero is no edge: w occurs, but h + w − w doesn't read it.
    expect(at2(`contract: {${VARS}, accepts: {a: [n, (- (+ h w) w)]}}`)).toEqual({
      outcome: "undetermined",
      free: ["w"],
    });
    // A block binds what it can, and n, which nothing reads, is left free.
    expect(at2(`contract: {${VARS}, accepts: {a: [(+ h w), (- h w)]}}`)).toEqual({
      outcome: "undetermined",
      free: ["n"],
    });
  });

  it("is beyond L2, needing monomial, for a product of unknowns with no under-determined part", () => {
    // conformance/l2/product.yaml.
    expect(at2(`contract: {${VARS}, accepts: {a: [n, (* h w), (+ h w)]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L2", extensions: ["monomial"] },
      at: "contract.for_some.h",
    });
  });

  it("is beyond L2 when stuck on a term above it, before blocks are counted", () => {
    expect(at2(`contract: {${VARS}, accepts: {a: [n, (+ h w), (- h (div w 2))]}}`)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L3" },
      at: "contract.accepts.a[2]/1",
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
        const roundOf = new Map<string, number>(d.reference.bindings.map((b) => [b.variable, b.round]));
        for (const k of d.reference.blocks) for (const v of k.unknowns) roundOf.set(v, k.round);
        for (const v of r.system.variables) expect(roundOf.has(v.name)).toBe(true);
        d.reference.blocks.forEach((k, i) => {
          const prev = d.reference.blocks[i - 1];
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
        expect(reordered && determine(reordered.system, L2)).toEqual(d);
      }),
      { numRuns: 300 },
    );
  });
});

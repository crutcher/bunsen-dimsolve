import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { type Expr, exprData, readExpr } from "./expr.js";
import type { Problem } from "./problems.js";
import { writeYaml } from "./result.js";
import { arbExpr } from "./testing/arbitraries.js";
import { isYamlFailure, readYaml, type YNode } from "./yaml.js";

function node(text: string): YNode {
  const n = readYaml(text);
  if (isYamlFailure(n)) throw new Error(n.message);
  return n;
}

function read(text: string, at = "e"): { expr: Expr | undefined; problems: Problem[] } {
  const problems: Problem[] = [];
  return { expr: readExpr(node(text), at, problems), problems };
}

function codes(text: string): string[] {
  return read(text)
    .problems.map((p) => `${p.at} ${p.code}`)
    .sort();
}

/** An expression's YAML text, as the tree writes it. */
function written(e: Expr): string {
  return writeYaml({ e: exprData(e) })
    .replace(/^e: /, "")
    .trimEnd();
}

describe("readExpr", () => {
  it("gives term paths, the operator not counted", () => {
    const { expr } = read("[$add, [$mul, h_win, tile], 2]", "a[1]");
    expect(expr?.kind === "list" && expr.args[0]?.kind === "list" && expr.args[0].args[1]?.at).toBe(
      "a[1].$add[0].$mul[1]",
    );
  });

  it("reads atoms: YAML integers, number atoms in strings, and names", () => {
    expect(read("3").expr).toMatchObject({ kind: "number" });
    expect(read("3/2").expr).toMatchObject({ kind: "number" });
    expect(read('"-7"').expr).toMatchObject({ kind: "number" });
    expect(read("h_win").expr).toMatchObject({ kind: "name", name: "h_win" });
  });

  it("names each step by the term's operator", () => {
    const { expr } = read("[$if, [$gt, h, 3], [$div, h, t], 1]", "a[0]");
    const cond = expr?.kind === "list" ? expr.args[0] : undefined;
    const then = expr?.kind === "list" ? expr.args[1] : undefined;
    expect(cond?.kind === "list" && cond.args[0]?.at).toBe("a[0].$if[0].$gt[0]");
    expect(then?.kind === "list" && then.args[1]?.at).toBe("a[0].$if[1].$div[1]");
  });

  it("reports each problem at its path", () => {
    expect(codes("[$add, h, w, $x]")).toEqual(["e.$add[2] syntax"]);
    expect(codes("[$neg, h, w]")).toEqual(["e arity"]);
    expect(codes("[$add, h, true]")).toEqual(["e.$add[1] reserved_name"]);
    expect(codes('[$add, "007", 1]')).toEqual(["e.$add[0] syntax"]);
    expect(codes("[$add, 1/9007199254740992, 1]")).toEqual(["e.$add[0] bound"]);
    expect(codes("off")).toEqual(["e reserved_name"]);
    expect(codes("[$if, [$lt, a, b]]")).toEqual([]);
  });

  it("checks every term, the arguments of a term with a problem of its own among them", () => {
    expect(codes("[$neg, a, off]")).toEqual(["e arity", "e.$neg[1] reserved_name"]);
    expect(codes("[$lt, a]")).toEqual(["e arity"]);
  });

  it("reads each argument as an expression position of its own", () => {
    expect(codes("[$add, a, {b: 1}]")).toEqual(["e.$add[1] wrong_kind"]);
    expect(codes("[$add, a, 1.5]")).toEqual(["e.$add[1] syntax"]);
    expect(codes("[$add, a, true]")).toEqual(["e.$add[1] reserved_name"]);
    expect(codes("[$add, a, null]")).toEqual(["e.$add[1] reserved_name"]);
    expect(codes("{a: 1}")).toEqual(["e wrong_kind"]);
    expect(codes("1.5")).toEqual(["e syntax"]);
  });

  it("refuses a string that is neither a number atom nor a name: S-expression text, an operator, $x", () => {
    expect(codes('"($add a b)"')).toEqual(["e syntax"]);
    expect(codes("$add")).toEqual(["e syntax"]);
    expect(codes("[$add, a, $neg]")).toEqual(["e.$add[1] syntax"]);
    expect(codes("[$add, a, $lt]")).toEqual(["e.$add[1] syntax"]);
    expect(codes("$x")).toEqual(["e syntax"]);
  });

  it("refuses a list that is empty or headed by no operator, and checks nothing inside it", () => {
    expect(codes("[foo, $x]")).toEqual(["e syntax"]);
    expect(codes("[]")).toEqual(["e syntax"]);
    expect(codes("[[$neg, a], b]")).toEqual(["e syntax"]);
    expect(codes("[$foo, a]")).toEqual(["e syntax"]);
    expect(codes("[add, a, b]")).toEqual(["e syntax"]);
    expect(codes("[1, a]")).toEqual(["e syntax"]);
    expect(codes("[foo, [$add, h]]")).toEqual(["e syntax"]);
    expect(codes("[$add, [[$neg], 1], $y]")).toEqual(["e.$add[0] syntax", "e.$add[1] syntax"]);
  });

  it("frees the operators' words as names, but if stays reserved", () => {
    expect(codes("[$add, max, div]")).toEqual([]);
    expect(codes("[$max, neg, abs, floor, ceil, min, mod]")).toEqual([]);
    expect(codes("max")).toEqual([]);
    expect(codes("[$add, if, 1]")).toEqual(["e.$add[0] reserved_name"]);
    expect(codes("if")).toEqual(["e reserved_name"]);
  });
});

describe("exprData", () => {
  it("writes each term as a flow list, numbers reduced", () => {
    const { expr } = read("[$lt, [$mul, 2, pad], 6/4]");
    expect(expr !== undefined && written(expr)).toBe('[$lt, [$mul, 2, pad], "3/2"]');
  });

  it("writes a long expression on one line, in flow style", () => {
    const long = `[$add, ${Array.from({ length: 40 }, (_, i) => `x${i}`).join(", ")}]`;
    const { expr } = read(long);
    expect(expr !== undefined && written(expr)).toBe(long);
  });

  it("gives back a written expression: reading it writes it the same", async () => {
    await fc.assert(
      fc.property(arbExpr, (e) => {
        const text = written(e);
        const again = read(text, "").expr;
        expect(again !== undefined && written(again)).toBe(text);
      }),
      { numRuns: 5000 },
    );
  });
});

import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { parseExpr, printExpr } from "./sexpr.js";
import { arbExpr } from "./testing/arbitraries.js";

function codes(text: string): string[] {
  const r = parseExpr(text, "e");
  return "problems" in r ? r.problems.map((p) => `${p.at} ${p.code}`) : [];
}

describe("parseExpr", () => {
  it("gives term paths, the operator not counted", () => {
    const r = parseExpr("($add ($mul h_win tile) 2)", "a[1]");
    expect("expr" in r && r.expr.kind === "list" && r.expr.args[0]?.kind === "list" && r.expr.args[0].args[1]?.at).toBe(
      "a[1].$add[0].$mul[1]",
    );
  });

  it("reports each problem at its path", () => {
    expect(codes("($add h")).toEqual(["e syntax"]);
    expect(codes("($add h w) 3")).toEqual(["e syntax"]);
    expect(codes("")).toEqual(["e syntax"]);
    expect(codes("($add h w $x)")).toEqual(["e.$add[2] syntax"]);
    expect(codes("($neg h w)")).toEqual(["e arity"]);
    expect(codes("($add h true)")).toEqual(["e.$add[1] reserved_name"]);
    expect(codes("(foo 1 2)")).toEqual(["e syntax"]);
    expect(codes("($add 007 1)")).toEqual(["e.$add[0] syntax"]);
    expect(codes("off")).toEqual(["e reserved_name"]);
    expect(codes("($if ($lt a b))")).toEqual([]);
  });

  it("takes an operator or a relation, $ and a word, only as a list's first token", () => {
    expect(codes("($add a $x)")).toEqual(["e.$add[1] syntax"]);
    expect(codes("($add a $neg)")).toEqual(["e.$add[1] syntax"]);
    expect(codes("($add a $lt)")).toEqual(["e.$add[1] syntax"]);
    expect(codes("($foo a)")).toEqual(["e syntax"]);
    expect(codes("(add a b)")).toEqual(["e syntax"]);
    expect(codes("(if ($lt a b))")).toEqual(["e syntax"]);
    expect(codes("($lt a)")).toEqual(["e arity"]);
  });

  it("frees the operators' words as names, but if stays reserved", () => {
    expect(codes("($add max div)")).toEqual([]);
    expect(codes("($max neg abs floor ceil min mod)")).toEqual([]);
    expect(codes("max")).toEqual([]);
    expect(codes("($add if 1)")).toEqual(["e.$add[0] reserved_name"]);
    expect(codes("if")).toEqual(["e reserved_name"]);
  });

  it("names each step by the list's first token as written, an operator or not", () => {
    const r = parseExpr("($if ($gt h 3) ($div h t) 1)", "a[0]");
    const e = "expr" in r ? r.expr : undefined;
    const cond = e?.kind === "list" ? e.args[0] : undefined;
    const then = e?.kind === "list" ? e.args[1] : undefined;
    expect(cond?.kind === "list" && cond.args[0]?.at).toBe("a[0].$if[0].$gt[0]");
    expect(then?.kind === "list" && then.args[1]?.at).toBe("a[0].$if[1].$div[1]");
    expect(codes("(foo $x)").sort()).toEqual(["e syntax", "e.foo[0] syntax"]);
    expect(codes("(foo ($add h))").sort()).toEqual(["e syntax", "e.foo[0] arity"]);
  });

  it("checks nothing inside a list whose first item is a list", () => {
    expect(codes("(($add h) $x true)")).toEqual(["e syntax"]);
    expect(codes("($add (($neg) 1) $y)").sort()).toEqual(["e.$add[0] syntax", "e.$add[1] syntax"]);
    expect(codes("()")).toEqual(["e syntax"]);
  });

  it("gives back a printed expression: parse(print(e)) prints as e", async () => {
    await fc.assert(
      fc.property(arbExpr, (e) => {
        const text = printExpr(e);
        const r = parseExpr(text, "");
        expect("expr" in r && printExpr(r.expr)).toBe(text);
      }),
    );
  });

  it("prints with single spaces and reduced numbers", () => {
    const r = parseExpr("( $lt  ($mul 2 pad)\n 6/4 )", "e");
    expect("expr" in r && printExpr(r.expr)).toBe("($lt ($mul 2 pad) 3/2)");
  });
});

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
    const r = parseExpr("(+ (* h_win tile) 2)", "a[1]");
    expect("expr" in r && r.expr.kind === "list" && r.expr.args[0]?.kind === "list" && r.expr.args[0].args[1]?.at).toBe(
      "a[1]/0/1",
    );
  });

  it("reports each problem at its path", () => {
    expect(codes("(+ h")).toEqual(["e syntax"]);
    expect(codes("(+ h w) 3")).toEqual(["e syntax"]);
    expect(codes("")).toEqual(["e syntax"]);
    expect(codes("(+ h w $x)")).toEqual(["e/2 syntax"]);
    expect(codes("(neg h w)")).toEqual(["e arity"]);
    expect(codes("(+ h true)")).toEqual(["e/1 reserved_name"]);
    expect(codes("(foo 1 2)")).toEqual(["e syntax"]);
    expect(codes("(+ 007 1)")).toEqual(["e/0 syntax"]);
    expect(codes("off")).toEqual(["e reserved_name"]);
    expect(codes("(if (< a b))")).toEqual([]);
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
    const r = parseExpr("( <  (* 2 pad)\n 6/4 )", "e");
    expect("expr" in r && printExpr(r.expr)).toBe("(< (* 2 pad) 3/2)");
  });
});

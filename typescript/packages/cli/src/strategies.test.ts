import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import {
  formatCorpusReport,
  IMPLEMENTED,
  readCase,
  resolveCase,
  runCorpus,
  strategy,
  type TargetConfig,
  targetLabel,
} from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import { noCounts, strategiesAgree, TARGETS } from "../../core/src/testing/strategies.js";
import { loadCorpus } from "./corpus.js";
import { GUARANTEES, main, parseTarget } from "./main.js";

const CORPUS = resolve(dirname(fileURLToPath(import.meta.url)), "../../../../conformance-v1");

describe("every strategy agrees over the conformance corpus", () => {
  it("on each instance's and each call's outcome, witness and shapes, and on reports, for every case within L5 with latent", () => {
    const files = loadCorpus(CORPUS);
    const counts = noCounts();
    let cases = 0;
    for (const f of files) {
      if (!f.path.endsWith(".yaml") || /\.(read|resolve|[^.]+\.result)\.yaml$/.test(f.path)) continue;
      const tree = readCase(f.text);
      if (!tree.ok) continue;
      const r = resolveCase(tree.tree);
      if (!r.ok) continue;
      cases++;
      expect(strategiesAgree(r.resolved, IMPLEMENTED, counts), f.path).toEqual([]);
    }
    expect(cases).toBeGreaterThan(50);
    // The corpus has factored blocks, eliminated ones, and acceptances and rejections, bare ones among them; blocks
    // that hold a quotient, and divisions bound with their dividends; calls split into cases, accepted by one,
    // rejected where several hold, and with a cases failure; powers inverted, and values with no exact root or log;
    // and nodes sealed over internal variables, and calls their existence conditions reject.
    const kinds = ["calls", "accepted", "rejected", "factored", "bare", "partBlocks", "forwardDivisions"] as const;
    const more = ["split", "splitAccepted", "ambiguous", "noCase", "powers", "inverse", "sealed", "existence"] as const;
    for (const k of [...kinds, ...more]) {
      expect(counts[k], `${k}: ${JSON.stringify(counts)}`).toBeGreaterThan(0);
    }
  });

  it.each(TARGETS.slice(1).map((t) => [targetLabel(t), t] as const))("passes the corpus under %s", (_, target) => {
    const report = runCorpus(loadCorpus(CORPUS), IMPLEMENTED, GUARANTEES, target);
    expect(report.malformed).toEqual([]);
    expect(report.results.filter((r) => r.status === "failed").length, formatCorpusReport(report)).toBe(0);
    expect(report.stageFiles.filter((r) => r.status === "failed").length, formatCorpusReport(report)).toBe(0);
    expect(report.results.filter((r) => r.status === "passed").length).toBeGreaterThan(0);
  });
});

describe("the command line's target options", () => {
  function run(...args: string[]): { code: number; out: string; err: string } {
    let out = "";
    let err = "";
    const code = main(
      args,
      (s) => {
        out += s;
      },
      (s) => {
        err += s;
      },
    );
    return { code, out, err };
  }

  it("read --strategies and --select, anywhere after the command", () => {
    const all: TargetConfig = {
      strategies: [strategy("factored"), strategy("reference")],
      select: "all",
    };
    expect(parseTarget(["conformance", "--select", "all", "dir", "--strategies", "factored,reference"])).toEqual({
      words: ["conformance", "dir"],
      target: all,
      targeted: true,
    });
    expect(parseTarget(["run", "case.yaml"])).toEqual({
      words: ["run", "case.yaml"],
      target: { strategies: [strategy("reference")], select: "first" },
      targeted: false,
    });
    expect(parseTarget(["run", "--select", "some"])).toMatch(/first or all/);
    expect(parseTarget(["run", "--strategies"])).toMatch(/takes a value/);
    expect(parseTarget(["run", "--strategies", "quick"])).toMatch(/not a strategy/);
    expect(parseTarget(["run", "--select", "all", "--select", "first"])).toMatch(/twice/);
  });

  it("run a case under each strategy, with the same result", () => {
    const outs = ["reference", "factored", "fast-reject"].map((s) =>
      run("run", `${CORPUS}/l2/taint.yaml`, "--strategies", s),
    );
    for (const o of outs) expect(o.code).toBe(0);
    expect(outs[0]?.out).toMatch(/outcome: rejected, failures: \[\{check: membership/);
    expect(new Set(outs.map((o) => o.out)).size).toBe(1);
    expect(run("run", `${CORPUS}/l2/taint.yaml`, "--strategies", "fast-reject", "--select", "all").out).toBe(
      outs[0]?.out,
    );
  });

  it("run the corpus under a strategy, and name it in the report", () => {
    const r = run("conformance", CORPUS, "--strategies", "fast-reject,factored", "--select", "all");
    expect(r.code).toBe(0);
    expect(r.out).toMatch(/strategies fast-reject,factored \(select all\)/);
  });

  it("refuse the options for read and resolve, and a wrong value", () => {
    expect(run("read", `${CORPUS}/l0/rounds.yaml`, "--select", "all").code).toBe(2);
    expect(run("conformance", CORPUS, "--strategies", "quick").code).toBe(2);
  });
});

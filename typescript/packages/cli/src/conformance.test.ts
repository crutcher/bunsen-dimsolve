import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { formatCorpusReport, IMPLEMENTED, runCorpus } from "@dimsolve/core";
import { describe, expect, it } from "vitest";
import { loadCorpus } from "./corpus.js";
import { GUARANTEES } from "./main.js";

const CORPUS = resolve(dirname(fileURLToPath(import.meta.url)), "../../../../conformance");

describe("the conformance corpus", () => {
  const report = runCorpus(loadCorpus(CORPUS), IMPLEMENTED, GUARANTEES);

  it("is well formed", () => {
    expect(report.malformed).toEqual([]);
  });

  it("passes every result within L0, under diagnostics and pruning, and skips the rest", () => {
    const failed = report.results.filter((r) => r.status === "failed");
    expect(failed.length, formatCorpusReport(report)).toBe(0);
    expect(report.counts.passed).toBeGreaterThan(0);
    for (const r of report.results) {
      if (r.status === "skipped") expect(r.label).not.toBe("L0");
      else expect(r.label).toBe("L0");
    }
  });
});

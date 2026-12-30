import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { formatCorpusReport, IMPLEMENTED, runCorpus } from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import { loadCorpus } from "./corpus.js";
import { GUARANTEES } from "./main.js";

const CORPUS = resolve(dirname(fileURLToPath(import.meta.url)), "../../../../conformance-v1");

describe("the conformance corpus, by stages", () => {
  const report = runCorpus(loadCorpus(CORPUS), IMPLEMENTED, GUARANTEES);

  it("runs under diagnostics, pruning and stages", () => {
    expect(GUARANTEES).toEqual({ diagnostics: true, pruning: true, stages: true });
  });

  it("is well formed", () => {
    expect(report.malformed).toEqual([]);
  });

  it("passes the stage files of every case, whatever its results' profiles", () => {
    const failed = report.stageFiles.filter((r) => r.status === "failed");
    expect(failed.length, formatCorpusReport(report)).toBe(0);
    const cases = loadCorpus(CORPUS).filter((f) => f.path.endsWith(".read.yaml"));
    expect(report.stageFiles.filter((s) => s.file.endsWith(".read.yaml")).length).toBe(cases.length);
    expect(report.counts.stagesPassed).toBeGreaterThan(cases.length);
  });

  it("passes every result within L5 with latent, L0's to L4's among them, run from its system file, and skips the rest", () => {
    const failed = report.results.filter((r) => r.status === "failed");
    expect(failed.length, formatCorpusReport(report)).toBe(0);
    expect(IMPLEMENTED).toEqual({ level: "L5", extensions: ["latent"] });
    const levels = ["L0", "L1", "L2", "L3", "L4", "L5"];
    const within = [...levels, ...levels.slice(2).map((l) => `${l}-latent`)];
    for (const label of [...levels, "L2-latent", "L4-latent", "L5-latent"]) {
      expect(report.results.filter((r) => r.label === label && r.status === "passed").length).toBeGreaterThan(0);
    }
    for (const r of report.results) {
      if (r.status === "skipped") expect(within).not.toContain(r.label);
      else expect(within).toContain(r.label);
    }
  });
});

describe("the conformance corpus, without stages", () => {
  const report = runCorpus(loadCorpus(CORPUS), IMPLEMENTED, { ...GUARANTEES, stages: false });

  it("passes every result within L5 with latent, run from its case, and reads no stage file", () => {
    expect(report.malformed).toEqual([]);
    expect(report.results.filter((r) => r.status === "failed")).toEqual([]);
    expect(report.stageFiles).toEqual([]);
    expect(formatCorpusReport(report)).toMatch(/stage files: not checked, without stages\n$/);
  });
});

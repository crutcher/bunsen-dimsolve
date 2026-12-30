import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { IMPLEMENTED, parseProfileLabel, withinProfile } from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import { checkCorpus, corpusCounts } from "./check.js";
import { loadCorpus } from "./corpus.js";
import { GUARANTEES } from "./main.js";
import { formatText } from "./report.js";

const CORPUS = resolve(dirname(fileURLToPath(import.meta.url)), "../../../../conformance");

describe("the conformance corpus, by stages", () => {
  const files = loadCorpus(CORPUS);
  const check = checkCorpus(files, { implemented: IMPLEMENTED, guarantees: GUARANTEES });
  const counts = corpusCounts(check);

  it("runs under diagnostics, pruning and stages", () => {
    expect(GUARANTEES).toEqual({ diagnostics: true, pruning: true, stages: true });
  });

  it("is well formed, every group and every case's folder", () => {
    expect(counts.malformed, formatText(check)).toBe(0);
    expect(counts.groupsMalformed, formatText(check)).toBe(0);
    expect(check.groups.length).toBeGreaterThan(10);
    expect(counts.kinds.index).toBe(0);
  });

  it("passes every case: its stage files, and each result within L5 with latent, run from its system file", () => {
    expect(counts.differ, formatText(check)).toBe(0);
    const cases = new Set(
      files.filter((f) => f.path.endsWith("/contract.yaml")).map((f) => f.path.slice(0, -"/contract.yaml".length)),
    );
    expect(counts.cases).toBe(cases.size);
    expect(counts.cases).toBeGreaterThan(150);
    expect(counts.passed).toBe(counts.cases);
  });

  it("proves every level within L5 with latent, and checks the rest, never or beyond it, at L5 with latent", () => {
    const levels = files.flatMap((f) => {
      const m = f.path.endsWith("/compiled.yaml") ? /^level: (.*)$/m.exec(f.text) : null;
      return m === null ? [] : [m[1] as string];
    });
    const beyond = levels.filter((l) => {
      const p = parseProfileLabel(l);
      return p === undefined || !withinProfile(p, IMPLEMENTED);
    });
    expect(levels.length).toBeGreaterThan(100);
    expect(beyond.length).toBeGreaterThan(0);
    expect(counts.levelsChecked).toBe(beyond.length);
    expect(check.cases.filter((x) => x.level === "proven")).toHaveLength(levels.length - beyond.length);
    expect(counts.kinds.level).toBe(0);
  });

  it("skips no profile, since every one pinned is within L5 with latent", () => {
    expect(IMPLEMENTED).toEqual({ level: "L5", extensions: ["latent"] });
    expect(counts.skipped).toBe(0);
  });
});

describe("the conformance corpus, without stages", () => {
  it("passes every case, each result run from its case document", () => {
    const check = checkCorpus(loadCorpus(CORPUS), {
      implemented: IMPLEMENTED,
      guarantees: { ...GUARANTEES, stages: false },
    });
    const counts = corpusCounts(check);
    expect(counts.passed, formatText(check)).toBe(counts.cases);
    expect(formatText(check)).toMatch(/guarantees: diagnostics, pruning\n/);
  });
});

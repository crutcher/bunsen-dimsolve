import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { type DmBlock, decompose, maximumMatching, underDetermined } from "./matching.js";

const COLUMNS = ["a", "b", "c", "d", "e"];

/** A bipartite graph over {@link COLUMNS}: up to five rows, each reading some columns. */
const arbGraph = fc.array(fc.subarray(COLUMNS), { maxLength: 5 });

describe("maximumMatching", () => {
  it("matches as many rows as can be", () => {
    expect(maximumMatching([["h", "w"], ["h"]]).size).toBe(2);
    expect(maximumMatching([["h"], ["h"]]).size).toBe(1);
    expect(maximumMatching([]).size).toBe(0);
  });

  it("matches each row to a column it reads, each once", async () => {
    await fc.assert(
      fc.property(arbGraph, (rows) => {
        const m = maximumMatching(rows);
        expect(new Set(m.values()).size).toBe(m.size);
        for (const [c, r] of m) expect(rows[r]).toContain(c);
      }),
    );
  });
});

describe("underDetermined", () => {
  it("gives the columns the equations don't determine", () => {
    // spec/levels.md, L1: h and w occur only in their sum, and z, defined from h, with them.
    expect(
      underDetermined(
        [
          ["h", "w"],
          ["z", "h"],
        ],
        ["h", "w", "z"],
      ),
    ).toEqual(["h", "w", "z"]);
    expect(underDetermined([["h", "w"], ["h"]], ["h", "w"])).toEqual([]);
    expect(underDetermined([["h"]], ["h", "w"])).toEqual(["w"]);
    // A perfect matching: no under-determined part, whatever the equations' rank.
    expect(
      underDetermined(
        [
          ["h", "w", "z"],
          ["h", "w", "z"],
          ["h", "w"],
        ],
        ["h", "w", "z"],
      ),
    ).toEqual([]);
  });

  it("doesn't depend on which maximum matching is found: the rows' order changes nothing", async () => {
    await fc.assert(
      fc.property(
        arbGraph.chain((rows) => fc.tuple(fc.constant(rows), fc.shuffledSubarray(rows, { minLength: rows.length }))),
        ([rows, shuffled]) => {
          expect(underDetermined(shuffled, COLUMNS)).toEqual(underDetermined(rows, COLUMNS));
        },
      ),
    );
  });

  it("holds more columns than rows that read them", async () => {
    await fc.assert(
      fc.property(arbGraph, (rows) => {
        const free = underDetermined(rows, COLUMNS);
        const readers = rows.filter((r) => r.some((c) => free.includes(c)));
        if (free.length > 0) expect(free.length).toBeGreaterThan(readers.length);
        expect(free.length > 0).toBe(maximumMatching(rows).size < COLUMNS.length);
      }),
    );
  });
});

describe("decompose", () => {
  it("orders the well-determined part's blocks block-lower-triangularly, each after those it reads", () => {
    // examples/blocks.yaml's first basis: a₀ and a₁ in h and w; p₁ in s and t; sum in n, h and w.
    const d = decompose(
      [
        ["h", "w"],
        ["h", "w"],
        ["s", "t"],
        ["h", "n", "w"],
      ],
      ["h", "n", "s", "t", "w"],
    );
    expect(d.under).toEqual(["s", "t"]);
    expect(d.over).toEqual([]);
    expect(d.blocks).toEqual([
      { rows: [0, 1], columns: ["h", "w"] },
      { rows: [3], columns: ["n"] },
    ]);
    // Written so that the block that reads comes first: the order is still the one it reads in.
    expect(decompose([["n", "h"], ["h"]], ["h", "n"]).blocks).toEqual([
      { rows: [1], columns: ["h"] },
      { rows: [0], columns: ["n"] },
    ]);
    // Of blocks that could go in either order, the lower first row first.
    expect(decompose([["w"], ["h"]], ["h", "w"]).blocks.map((b) => b.rows)).toEqual([[0], [1]]);
  });

  it("finds the over-determined part: more rows than the columns they read", () => {
    const d = decompose([["h"], ["h"], ["w"]], ["h", "w"]);
    expect(d.over).toEqual([0, 1]);
    expect(d.blocks).toEqual([{ rows: [2], columns: ["w"] }]);
  });

  it("gives the same parts and blocks whatever maximum matching it finds: the rows' order changes nothing", async () => {
    const columns = ["a", "b", "c", "d"];
    const arbRows = fc.array(fc.subarray(columns), { minLength: 1, maxLength: 5 });
    await fc.assert(
      fc.property(
        arbRows.chain((rows) =>
          fc.tuple(fc.constant(rows), fc.shuffledSubarray([...rows.keys()], { minLength: rows.length })),
        ),
        ([rows, order]) => {
          const d = decompose(rows, columns);
          const p = decompose(
            order.map((i) => rows[i] as string[]),
            columns,
          );
          const back = (b: DmBlock) => [...b.rows.map((i) => order[i] as number)].sort((x, y) => x - y);
          const asSets = (bs: readonly DmBlock[], f: (b: DmBlock) => number[]) =>
            bs.map((b) => `${f(b).join(",")}|${b.columns.join(",")}`).sort();
          expect(p.under).toEqual(d.under);
          expect(p.over.map((i) => order[i]).sort()).toEqual([...d.over].sort());
          expect(asSets(p.blocks, back)).toEqual(asSets(d.blocks, (b) => [...b.rows]));
          // Each block reads, among the well-determined columns, only its own and those of blocks before it.
          const seen = new Set<string>();
          const well = new Set(d.blocks.flatMap((b) => b.columns));
          for (const b of d.blocks) {
            for (const c of b.columns) seen.add(c);
            for (const r of b.rows) for (const c of rows[r] ?? []) if (well.has(c)) expect(seen.has(c)).toBe(true);
          }
        },
      ),
      { numRuns: 1000 },
    );
  });
});

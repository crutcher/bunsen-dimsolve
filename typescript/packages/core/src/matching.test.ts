import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { maximumMatching, underDetermined } from "./matching.js";

const COLUMNS = ["a", "b", "c", "d", "e"];

/** A bipartite graph over {@link COLUMNS}: up to five rows, each reading some columns. */
const arbGraph = fc.array(fc.subarray(COLUMNS), { maxLength: 5 });

describe("maximumMatching", () => {
  it("matches as many rows as can be", () => {
    expect(maximumMatching([["h", "w"], ["h"]]).size).toBe(2);
    expect(maximumMatching([["h"], ["h"]]).size).toBe(1);
    expect(maximumMatching([]).size).toBe(0);
  });

  it("matches each row to a column it reads, each once", () => {
    fc.assert(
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

  it("doesn't depend on which maximum matching is found: the rows' order changes nothing", () => {
    fc.assert(
      fc.property(
        arbGraph.chain((rows) => fc.tuple(fc.constant(rows), fc.shuffledSubarray(rows, { minLength: rows.length }))),
        ([rows, shuffled]) => {
          expect(underDetermined(shuffled, COLUMNS)).toEqual(underDetermined(rows, COLUMNS));
        },
      ),
    );
  });

  it("holds more columns than rows that read them", () => {
    fc.assert(
      fc.property(arbGraph, (rows) => {
        const free = underDetermined(rows, COLUMNS);
        const readers = rows.filter((r) => r.some((c) => free.includes(c)));
        if (free.length > 0) expect(free.length).toBeGreaterThan(readers.length);
        expect(free.length > 0).toBe(maximumMatching(rows).size < COLUMNS.length);
      }),
    );
  });
});

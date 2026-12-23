/**
 * Bipartite matching, and the under-determined part of the Dulmage–Mendelsohn decomposition (spec/levels.md, L1:
 * Undetermined).
 *
 * The graph has a row for each equation and a column for each unknown, with an edge wherever the equation reads the
 * unknown. A maximum matching pairs as many rows with columns as can be. The **under-determined part** holds the
 * columns that some maximum matching leaves unmatched, and every column reachable from them by an alternating path:
 * from a column to a row that reads it, then on to the column that row is matched with. It is the same for every
 * maximum matching, so it doesn't depend on which one {@link maximumMatching} finds. Its columns outnumber the rows
 * they occur in: the equations don't determine them.
 *
 * @module
 */
import { compareText } from "./path.js";

/** A bipartite graph: for each row, the columns it reads. */
export type Bipartite = readonly (readonly string[])[];

/**
 * A maximum matching of a bipartite graph, as each matched column's row, by Kuhn's augmenting paths.
 *
 * @example
 * ```ts
 * maximumMatching([["h", "w"], ["h"]]); // Map { "w" => 0, "h" => 1 }
 * ```
 */
export function maximumMatching(rows: Bipartite): Map<string, number> {
  const rowOf = new Map<string, number>();
  const augment = (r: number, seen: Set<string>): boolean => {
    for (const c of rows[r] ?? []) {
      if (seen.has(c)) continue;
      seen.add(c);
      const other = rowOf.get(c);
      if (other === undefined || augment(other, seen)) {
        rowOf.set(c, r);
        return true;
      }
    }
    return false;
  };
  rows.forEach((_, r) => {
    augment(r, new Set());
  });
  return rowOf;
}

/**
 * The columns of the under-determined part of a bipartite graph, sorted: those a maximum matching leaves
 * unmatched, and those reachable from them by alternating paths. A column no row reads is among them.
 *
 * @example
 * ```ts
 * underDetermined([["h", "w"], ["z", "h"]], ["h", "w", "z"]); // ["h", "w", "z"]
 * underDetermined([["h", "w"], ["h"]], ["h", "w"]); // []
 * ```
 */
export function underDetermined(rows: Bipartite, columns: readonly string[]): string[] {
  const rowOf = maximumMatching(rows);
  const readers = new Map<string, number[]>(columns.map((c) => [c, []]));
  rows.forEach((cs, r) => {
    for (const c of cs) readers.get(c)?.push(r);
  });
  const matchedColumn = new Map<number, string>([...rowOf].map(([c, r]) => [r, c]));
  const reached = new Set(columns.filter((c) => !rowOf.has(c)));
  const queue = [...reached];
  for (let c = queue.shift(); c !== undefined; c = queue.shift()) {
    for (const r of readers.get(c) ?? []) {
      const next = matchedColumn.get(r);
      if (next !== undefined && !reached.has(next)) {
        reached.add(next);
        queue.push(next);
      }
    }
  }
  return [...reached].sort(compareText);
}

/**
 * Bipartite matching, and the Dulmage–Mendelsohn decomposition (spec/levels.md, L1: Undetermined; L2: A round of
 * blocks).
 *
 * The graph has a row for each equation and a column for each unknown, with an edge wherever the equation reads the
 * unknown, or, at L2, wherever its coefficient on the unknown is not zero. A maximum matching pairs as many rows with
 * columns as can be. The **under-determined part** holds the columns that some maximum matching leaves unmatched,
 * and every column reachable from them by an alternating path: from a column to a row that reads it, then on to the
 * column that row is matched with. Its columns outnumber the rows they occur in: the equations don't determine them.
 * The **over-determined part** holds, likewise, the rows reachable from unmatched rows. The rest is the
 * **well-determined part**, square, whose **blocks** are the sets of rows that read each other's matched columns,
 * in a **block-lower-triangular order** ({@link decompose}). All of them are the same for every maximum matching, so
 * they don't depend on which one {@link maximumMatching} finds.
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

/** A block of the well-determined part: rows and the columns they are matched with, as many of each. */
export interface DmBlock {
  /** The rows, ascending. */
  readonly rows: readonly number[];
  /** The columns, sorted. */
  readonly columns: readonly string[];
}

/** The Dulmage–Mendelsohn decomposition of a bipartite graph, with the well-determined part's blocks in order. */
export interface Decomposition {
  /** The columns of the under-determined part, sorted ({@link underDetermined}). */
  readonly under: readonly string[];
  /** The rows of the over-determined part, ascending: those some maximum matching leaves unmatched, and theirs. */
  readonly over: readonly number[];
  /**
   * The well-determined part's blocks, in block-lower-triangular order: each block reads, among the columns of the
   * well-determined part, only its own and those of blocks before it. Of blocks that could go in either order, the
   * one with the lower first row comes first.
   */
  readonly blocks: readonly DmBlock[];
}

/**
 * The Dulmage–Mendelsohn decomposition of a bipartite graph (spec/levels.md, L2: A round of blocks): its
 * under-determined part, its over-determined part, and the blocks of its well-determined part, the strongly
 * connected components of the rows, each reading the columns matched with the others, in block-lower-triangular
 * order. The parts and the blocks are the same for every maximum matching.
 *
 * @example
 * ```ts
 * // h + w, h − w, then n − h − w: the block {0, 1} binds h and w, then {2} binds n.
 * decompose([["h", "w"], ["h", "w"], ["h", "n", "w"]], ["h", "n", "w"]).blocks;
 * // [{ rows: [0, 1], columns: ["h", "w"] }, { rows: [2], columns: ["n"] }]
 * ```
 */
export function decompose(rows: Bipartite, columns: readonly string[]): Decomposition {
  const rowOf = maximumMatching(rows);
  const columnOf = new Map<number, string>([...rowOf].map(([c, r]) => [r, c]));
  const under = new Set(underDetermined(rows, columns));
  const underRows = new Set(rows.flatMap((cs, r) => (cs.some((c) => under.has(c)) ? [r] : [])));

  // The over-determined part: rows reached from unmatched rows by alternating paths.
  const over = new Set(rows.flatMap((_, r) => (columnOf.has(r) ? [] : [r])));
  const queue = [...over];
  for (let r = queue.shift(); r !== undefined; r = queue.shift()) {
    for (const c of rows[r] ?? []) {
      const next = rowOf.get(c);
      if (next !== undefined && !over.has(next)) {
        over.add(next);
        queue.push(next);
      }
    }
  }

  // The well-determined part: each row reads the rows its columns are matched with. Tarjan's strongly connected
  // components, then their order, each after those it reads, the lowest first row first.
  const well = rows.flatMap((_, r) => (underRows.has(r) || over.has(r) || !columnOf.has(r) ? [] : [r]));
  const wellSet = new Set(well);
  const reads = (r: number) =>
    (rows[r] ?? []).flatMap((c) => {
      const s = rowOf.get(c);
      return s !== undefined && s !== r && wellSet.has(s) ? [s] : [];
    });
  const index = new Map<number, number>();
  const low = new Map<number, number>();
  const stack: number[] = [];
  const onStack = new Set<number>();
  const component = new Map<number, number>();
  const components: number[][] = [];
  const strong = (v: number) => {
    index.set(v, index.size);
    low.set(v, index.get(v) as number);
    stack.push(v);
    onStack.add(v);
    for (const w of reads(v)) {
      if (!index.has(w)) {
        strong(w);
        low.set(v, Math.min(low.get(v) as number, low.get(w) as number));
      } else if (onStack.has(w)) low.set(v, Math.min(low.get(v) as number, index.get(w) as number));
    }
    if (low.get(v) === index.get(v)) {
      const members: number[] = [];
      for (let w = stack.pop(); w !== undefined; w = stack.pop()) {
        onStack.delete(w);
        component.set(w, components.length);
        members.push(w);
        if (w === v) break;
      }
      components.push(members.sort((a, b) => a - b));
    }
  };
  for (const r of well) if (!index.has(r)) strong(r);

  const before = components.map(
    (members, k) =>
      new Set(
        members
          .flatMap(reads)
          .map((s) => component.get(s) as number)
          .filter((j) => j !== k),
      ),
  );
  const placed = new Set<number>();
  const blocks: DmBlock[] = [];
  while (placed.size < components.length) {
    let next: number | undefined;
    components.forEach((members, k) => {
      if (placed.has(k) || ![...(before[k] ?? [])].every((j) => placed.has(j))) return;
      if (next === undefined || (members[0] as number) < ((components[next] as number[])[0] as number)) next = k;
    });
    if (next === undefined) break;
    placed.add(next);
    const members = components[next] as number[];
    blocks.push({ rows: members, columns: members.map((r) => columnOf.get(r) as string).sort(compareText) });
  }
  return { under: [...under].sort(compareText), over: [...over].sort((a, b) => a - b), blocks };
}

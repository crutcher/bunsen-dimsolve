/**
 * A corpus file's text, cut into its top-level keys as written, so that a page shows a file's parts exactly as the
 * corpus writes them: its flow style, its comments, and a file that YAML can't read. Pure: the theme's components
 * use it in the browser, and the build's pages in Node.
 *
 * @module
 */

/** A top-level part of a YAML file: a key's lines, or the lines before the first key. */
export interface TopBlock {
  /** The key, unquoted, or `undefined` for the lines before the first key. */
  readonly key: string | undefined;
  /** The block's lines, the key's own line first. */
  readonly text: string;
}

const TOP_KEY = /^(?:"([^"]*)"|'([^']*)'|([^\s#'"\-?:[{][^:]*?)):(?:\s|$)/;

/**
 * Cuts a YAML file's text into its top-level blocks: each line that starts a key at the left margin starts a block,
 * and every line after it, indented, blank or a comment, is the block's.
 *
 * @example
 * ```ts
 * topBlocks("name: t\ngiven: {x: [1]}\n").map((b) => b.key); // ["name", "given"]
 * ```
 */
export function topBlocks(text: string): TopBlock[] {
  const blocks: { key: string | undefined; lines: string[] }[] = [{ key: undefined, lines: [] }];
  for (const line of text.replace(/\n$/, "").split("\n")) {
    const m = TOP_KEY.exec(line);
    if (m !== null) blocks.push({ key: m[1] ?? m[2] ?? m[3], lines: [line] });
    else blocks[blocks.length - 1]?.lines.push(line);
  }
  return blocks
    .filter((b) => b.key !== undefined || b.lines.some((l) => l.trim() !== ""))
    .map((b) => ({ key: b.key, text: b.lines.join("\n") }));
}

/**
 * A YAML file's text less the top-level keys named, and less a leading comment, trimmed.
 *
 * @example
 * ```ts
 * withoutKeys("name: t\nlabel: T\nfor_some: {}\n", ["name", "label"]); // "for_some: {}"
 * ```
 */
export function withoutKeys(text: string, keys: readonly string[]): string {
  return topBlocks(text)
    .filter((b) => b.key !== undefined && !keys.includes(b.key))
    .map((b) => b.text)
    .join("\n")
    .trim();
}

/**
 * A YAML file's text with only the top-level keys named, in the order written, trimmed.
 *
 * @example
 * ```ts
 * onlyKeys("name: t\ninstance: k3\ngiven: {x: [1]}\nexpect: {outcome: accepted}\n", ["instance", "given"]);
 * // "instance: k3\ngiven: {x: [1]}"
 * ```
 */
export function onlyKeys(text: string, keys: readonly string[]): string {
  return topBlocks(text)
    .filter((b) => b.key !== undefined && keys.includes(b.key))
    .map((b) => b.text)
    .join("\n")
    .trim();
}

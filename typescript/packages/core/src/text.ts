/**
 * A contract's text (spec/format.md, Text): its `label` and its `description`. They describe the contract and have
 * no meaning for a solve: read checks them and keeps them in the tree, and resolve leaves them out of the system.
 *
 * A character is a Unicode code point. A {@link Label} is at most {@link LABEL_LENGTH} characters, with no control
 * character, so no line break; a {@link Description} has no control character but the line feed. Each keeps its
 * rule in its private constructor: one is made only by {@link Label.parse} or {@link Description.parse}, which give
 * a {@link TextFault} for a string that breaks the rule, read's `text_form`.
 *
 * @module
 */

/** The most characters (code points) a label holds. */
export const LABEL_LENGTH = 80;

/** Why a string breaks the text rules: a message for a reader. */
export interface TextFault {
  /** The message: this implementation's own. */
  readonly fault: string;
}

/**
 * Whether a code point is a control character: U+0000 to U+001F, or U+007F to U+009F.
 *
 * @example
 * ```ts
 * isControl(0x0a); // true: the line feed
 * isControl(0x85); // true: next line, a C1 control
 * isControl(0x2028); // false: the line separator is not a control character
 * ```
 */
export function isControl(cp: number): boolean {
  return cp <= 0x1f || (cp >= 0x7f && cp <= 0x9f);
}

function showCodePoint(cp: number): string {
  return `U+${cp.toString(16).toUpperCase().padStart(4, "0")}`;
}

/** The first control character of a text that `allowed` does not let through, if any. */
function firstControl(text: string, allowed: (cp: number) => boolean): number | undefined {
  for (const ch of text) {
    const cp = ch.codePointAt(0) as number;
    if (isControl(cp) && !allowed(cp)) return cp;
  }
  return undefined;
}

/**
 * A contract's `label`: a one-line title of at most {@link LABEL_LENGTH} characters, with no control character.
 *
 * @example
 * ```ts
 * const l = Label.parse("Padding: one past the given dim");
 * l instanceof Label && l.text; // "Padding: one past the given dim"
 * Label.parse("two\nlines"); // { fault: "a label has no control character: U+000A" }
 * Label.parse("x".repeat(81)); // { fault: "a label is at most 80 characters; this one is 81" }
 * ```
 */
export class Label {
  /** The label, as read. */
  readonly text: string;

  private constructor(text: string) {
    this.text = text;
  }

  /** A label, or why the text is not one. */
  static parse(text: string): Label | TextFault {
    const length = [...text].length;
    if (length > LABEL_LENGTH) {
      return { fault: `a label is at most ${LABEL_LENGTH} characters; this one is ${length}` };
    }
    const cp = firstControl(text, () => false);
    if (cp !== undefined) return { fault: `a label has no control character: ${showCodePoint(cp)}` };
    return new Label(text);
  }
}

/**
 * A contract's `description`: free text over any number of lines, with no control character but the line feed.
 *
 * @example
 * ```ts
 * const d = Description.parse("The yielded dim.\n\nIt is one past the accepted one.\n");
 * d instanceof Description && d.text.split("\n").length; // 4
 * Description.parse("a\tb"); // { fault: "a description has no control character but the line feed: U+0009" }
 * ```
 */
export class Description {
  /** The description, as read. */
  readonly text: string;

  private constructor(text: string) {
    this.text = text;
  }

  /** A description, or why the text is not one. */
  static parse(text: string): Description | TextFault {
    const cp = firstControl(text, (c) => c === 0x0a);
    if (cp !== undefined) {
      return { fault: `a description has no control character but the line feed: ${showCodePoint(cp)}` };
    }
    return new Description(text);
  }
}

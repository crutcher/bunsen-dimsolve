import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import { arbBadDescriptionText, arbBadLabelText, arbDescriptionText, arbLabelText } from "./testing/arbitraries.js";
import { Description, isControl, LABEL_LENGTH, Label } from "./text.js";

const codePoints = (t: string) => [...t].map((c) => c.codePointAt(0) as number);

describe("isControl", () => {
  it("is U+0000 to U+001F and U+007F to U+009F, and nothing else", () => {
    expect([0x00, 0x0a, 0x1f, 0x7f, 0x85, 0x9f].every(isControl)).toBe(true);
    expect([0x20, 0x7e, 0xa0, 0x2028, 0x2029, 0xfeff, 0x1f600].some(isControl)).toBe(false);
  });
});

describe("Label", () => {
  it("keeps a label as read, and counts code points, not UTF-16 units", () => {
    const l = Label.parse("Padding: one past the given dim");
    expect(l instanceof Label && l.text).toBe("Padding: one past the given dim");
    // 80 characters past the Basic Multilingual Plane are 160 UTF-16 units, and still a label.
    expect(Label.parse("😀".repeat(LABEL_LENGTH))).toBeInstanceOf(Label);
    expect(Label.parse("😀".repeat(LABEL_LENGTH + 1))).toHaveProperty("fault");
    expect(Label.parse("")).toBeInstanceOf(Label);
  });

  it("refuses a line break and any other control character, and lets through U+2028, which is none", () => {
    for (const t of ["two\nlines", "a\tb", "a\rb", "a\u0085b", "a\u007fb"])
      expect(Label.parse(t)).toHaveProperty("fault");
    expect(Label.parse("a\u2028b")).toBeInstanceOf(Label);
  });

  it("is made exactly from a text of at most 80 characters with no control character", async () => {
    await fc.assert(
      fc.property(fc.oneof(arbLabelText, arbBadLabelText, fc.string({ unit: "binary", maxLength: 90 })), (t) => {
        const ok = [...t].length <= LABEL_LENGTH && !codePoints(t).some(isControl);
        const l = Label.parse(t);
        expect(l instanceof Label).toBe(ok);
        if (l instanceof Label) expect(l.text).toBe(t);
      }),
    );
  });
});

describe("Description", () => {
  it("keeps lines, and refuses any control character but the line feed", () => {
    const d = Description.parse("The yielded dim.\n\nOne past the accepted one, ≥ 1.\n");
    expect(d instanceof Description && d.text).toBe("The yielded dim.\n\nOne past the accepted one, ≥ 1.\n");
    expect(Description.parse("x".repeat(500))).toBeInstanceOf(Description);
    for (const t of ["a\tb", "a\r\nb", "a\u0000", "\u009f"]) expect(Description.parse(t)).toHaveProperty("fault");
  });

  it("is made exactly from a text whose only control character is the line feed", async () => {
    await fc.assert(
      fc.property(
        fc.oneof(arbDescriptionText, arbBadDescriptionText, fc.string({ unit: "binary", maxLength: 40 })),
        (t) => {
          const ok = !codePoints(t).some((c) => isControl(c) && c !== 0x0a);
          const d = Description.parse(t);
          expect(d instanceof Description).toBe(ok);
          if (d instanceof Description) expect(d.text).toBe(t);
        },
      ),
    );
  });
});

/**
 * Case selectors (conformance/README.md, The reference's check): which cases, and which parts of each, a check
 * covers. A selector is a glob over case ids, each a case's path, `levels/l0/rounds`, and, after a colon, one part of each
 * case: `normalized`; `resolved`, with each test's `resolved`; `compiled`, or `compiled/<label>` for what the results
 * share and one profile's entry; `tests`, or `tests/<glob>` for the tests whose names match.
 *
 * In a glob, `*` matches any text, `/` included, `?` one character, and `{a,b}` either alternative.
 *
 * @module
 */

/** One part of a case that a selector names. */
export type Part =
  | { readonly kind: "normalized" }
  | { readonly kind: "resolved" }
  | { readonly kind: "compiled"; readonly label?: string }
  | { readonly kind: "tests"; readonly names?: RegExp };

/** A selector: a glob over case ids, and the part of each case it names, or the whole case. */
export interface Selector {
  /** The text, as given. */
  readonly text: string;
  /** The glob over case ids. */
  readonly cases: RegExp;
  /** The part, or `undefined` for the whole case. */
  readonly part: Part | undefined;
}

/** What a check covers of one case. */
export interface Selection {
  /** `normalized.yaml`. */
  readonly normalized: boolean;
  /** `resolved.yaml`, and each test's `resolved`. */
  readonly resolved: boolean;
  /** What `compiled.yaml`'s results share: the outcome, the problems, the signature. */
  readonly shared: boolean;
  /** Which profiles' entries in `compiled.yaml`: all, or those whose labels are listed. */
  readonly profiles: "all" | ReadonlySet<string>;
  /** Which tests' claims: all, or those whose names match one of these. */
  readonly tests: "all" | readonly RegExp[];
}

/** Everything of a case. */
export const WHOLE: Selection = { normalized: true, resolved: true, shared: true, profiles: "all", tests: "all" };

/** Turns a glob's text into a regular expression's source, or an error. */
function globSource(glob: string): string | { error: string } {
  let out = "";
  let depth = 0;
  for (const ch of glob) {
    if (ch === "*") out += ".*";
    else if (ch === "?") out += ".";
    else if (ch === "{") {
      depth++;
      out += "(?:";
    } else if (ch === "}" && depth > 0) {
      depth--;
      out += ")";
    } else if (ch === "," && depth > 0) out += "|";
    else out += ch.replace(/[\\^$.*+?()[\]{}|/]/g, "\\$&");
  }
  if (depth > 0) return { error: `the glob '${glob}' has an unclosed {` };
  return out;
}

/**
 * Reads a glob: a regular expression that matches the whole of a text the glob matches.
 *
 * @example
 * ```ts
 * parseGlob("l{0,1}/*").test("l1/rounds"); // true
 * parseGlob("l?/r*").test("l10/rounds"); // false
 * ```
 */
export function parseGlob(glob: string): RegExp | string {
  const source = globSource(glob);
  if (typeof source !== "string") return source.error;
  return new RegExp(`^${source}$`, "u");
}

/**
 * Reads a selector, `<glob>` or `<glob>:<part>`: the selector, or why it is not one.
 *
 * @example
 * ```ts
 * parseSelector("l2/*:compiled/L2"); // { text: …, cases: /^l2\/.*$/u, part: { kind: "compiled", label: "L2" } }
 * parseSelector("l2/x:witness"); // "the part 'witness' is not normalized, resolved, compiled[/LABEL] or tests[/GLOB]"
 * ```
 */
export function parseSelector(text: string): Selector | string {
  const colon = text.indexOf(":");
  const caseGlob = colon < 0 ? text : text.slice(0, colon);
  const cases = parseGlob(caseGlob);
  if (typeof cases === "string") return cases;
  if (colon < 0) return { text, cases, part: undefined };
  const partText = text.slice(colon + 1);
  const slash = partText.indexOf("/");
  const head = slash < 0 ? partText : partText.slice(0, slash);
  const rest = slash < 0 ? undefined : partText.slice(slash + 1);
  if ((head === "normalized" || head === "resolved") && rest === undefined)
    return { text, cases, part: { kind: head } };
  if (head === "compiled") {
    return { text, cases, part: rest === undefined ? { kind: "compiled" } : { kind: "compiled", label: rest } };
  }
  if (head === "tests") {
    if (rest === undefined) return { text, cases, part: { kind: "tests" } };
    const names = parseGlob(rest);
    if (typeof names === "string") return names;
    return { text, cases, part: { kind: "tests", names } };
  }
  return `the part '${partText}' is not normalized, resolved, compiled[/LABEL] or tests[/GLOB]`;
}

/**
 * What the selectors cover of a case: the union of what each that matches its id names, or `undefined` when none
 * matches. With no selectors, every case is covered whole.
 *
 * @example
 * ```ts
 * selectionFor("levels/l2/rank", []); // WHOLE
 * selectionFor("levels/l2/rank", [parseSelector("levels/l2/*:normalized") as Selector])?.normalized; // true
 * ```
 */
export function selectionFor(id: string, selectors: readonly Selector[]): Selection | undefined {
  if (selectors.length === 0) return WHOLE;
  const matching = selectors.filter((s) => s.cases.test(id));
  if (matching.length === 0) return undefined;
  if (matching.some((s) => s.part === undefined)) return WHOLE;
  let normalized = false;
  let resolved = false;
  let shared = false;
  let profiles: "all" | Set<string> = new Set();
  let tests: "all" | RegExp[] = [];
  for (const s of matching) {
    const p = s.part as Part;
    if (p.kind === "normalized") normalized = true;
    else if (p.kind === "resolved") resolved = true;
    else if (p.kind === "compiled") {
      shared = true;
      if (p.label === undefined) profiles = "all";
      else if (profiles !== "all") profiles.add(p.label);
    } else if (p.names === undefined) tests = "all";
    else if (tests !== "all") tests.push(p.names);
  }
  return { normalized, resolved, shared, profiles, tests };
}

/**
 * Whether a selection covers a profile's entry.
 *
 * @example
 * ```ts
 * coversProfile(WHOLE, "L2"); // true
 * ```
 */
export function coversProfile(s: Selection, label: string): boolean {
  return s.profiles === "all" || s.profiles.has(label);
}

/**
 * Whether a selection covers a test's claim.
 *
 * @example
 * ```ts
 * coversTest({ ...WHOLE, tests: [/^f/] }, "fits"); // true
 * ```
 */
export function coversTest(s: Selection, name: string): boolean {
  return s.tests === "all" || s.tests.some((r) => r.test(name));
}

/**
 * Whether a selection covers any test's claim.
 *
 * @example
 * ```ts
 * coversAnyTest({ ...WHOLE, tests: [] }); // false
 * ```
 */
export function coversAnyTest(s: Selection): boolean {
  return s.tests === "all" || s.tests.length > 0;
}

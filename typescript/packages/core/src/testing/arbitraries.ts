/**
 * fast-check arbitraries for the core's domain types, shared by the property tests. Test-only: the build leaves
 * this directory out.
 *
 * @module
 */
import * as fc from "fast-check";
import type { Expr } from "../expr.js";
import { Rat } from "../rational.js";
import type {
  At,
  CaseTree,
  ContractTree,
  Entry,
  InstanceTree,
  InvocationTree,
  LetTree,
  MembershipTree,
  RequiresTree,
} from "../read.js";
import { arityOk, type Operator, RELATIONS, VALUE_OPERATORS } from "../syntax.js";
import { Description, isControl, LABEL_LENGTH, Label } from "../text.js";
import type { YNode } from "../yaml.js";

/** Any rational, from small numerators and denominators, so that laws reach equal values often. */
export const arbRat: fc.Arbitrary<Rat> = fc
  .tuple(fc.bigInt({ min: -60n, max: 60n }), fc.bigInt({ min: 1n, max: 12n }))
  .map(([n, d]) => Rat.of(n, d));

/** Names that are not reserved, `x_`-prefixed and YAML-ambiguous ones among them. */
const NAMES = ["h", "w_win", "n", "y", "x1", "x_win", "tile", "pad"] as const;

/** Any well-formed expression over a few names, with operators and relations at an arity each takes. */
export const arbExpr: fc.Arbitrary<Expr> = fc.letrec<{ e: Expr }>((tie) => ({
  e: fc.oneof(
    { depthSize: "small", withCrossShrink: true },
    arbRat.map((value): Expr => ({ kind: "number", value, at: "" })),
    fc.constantFrom(...NAMES).map((name): Expr => ({ kind: "name", name, at: "" })),
    fc
      .tuple(fc.constantFrom<Operator>(...VALUE_OPERATORS, "$eq"), fc.array(tie("e"), { minLength: 1, maxLength: 4 }))
      .filter(([op, args]) => arityOk(op, args.length))
      .map(([op, args]): Expr => ({ kind: "list", op, args, at: "" })),
  ),
})).e;

function at<T>(value: T): At<T> {
  return { value, at: "" };
}

/** Entries with distinct names, in a random order. */
function arbEntries<T>(value: fc.Arbitrary<T>, maxLength = 3): fc.Arbitrary<Entry<T>[]> {
  return fc
    .uniqueArray(fc.constantFrom(...NAMES), { maxLength })
    .chain((names) =>
      fc
        .tuple(...names.map(() => value))
        .map((vs) => vs.map((v, i) => ({ name: names[i] as string, at: "", value: v }))),
    );
}

/** A membership as read writes it: any `domain` word, any keys, whatever resolve would make of them. */
const arbMembershipTree: fc.Arbitrary<MembershipTree> = fc
  .record(
    {
      domain: fc.constantFrom("int", "rat", "int_ge_1", "rat_ne_0", "real"),
      ge: arbRat,
      gt: arbRat,
      le: arbRat,
      lt: arbRat,
      ne: fc.oneof(arbRat, fc.array(arbRat, { maxLength: 3 })),
      mod: arbRat,
      rem: arbRat,
      witness: fc.constantFrom("public", "internal", "hidden"),
    },
    { requiredKeys: ["domain"] },
  )
  .map((r) => {
    const out: { -readonly [K in keyof MembershipTree]: MembershipTree[K] } = { at: "", domain: at(r.domain) };
    for (const k of ["ge", "gt", "le", "lt", "mod", "rem"] as const) {
      const v = r[k];
      if (v !== undefined) out[k] = at(v);
    }
    if (r.ne !== undefined) out.ne = at(r.ne);
    if (r.witness !== undefined) out.witness = at(r.witness);
    return out;
  });

const arbLet: fc.Arbitrary<LetTree> = fc.oneof(
  arbExpr.map((be) => ({ be })),
  fc.tuple(arbExpr, arbMembershipTree).map(([be, membership]) => ({ be, membership })),
);

const arbRequires: fc.Arbitrary<RequiresTree> = fc
  .tuple(arbExpr, fc.array(arbExpr, { maxLength: 2 }), arbMembershipTree)
  .map(([term, when, membership]) => ({ term, when, membership }));

const arbDims = fc.array(arbExpr, { maxLength: 3 });

/**
 * One character of a label or a description, no control character: printable ASCII most often, YAML's indicators,
 * and characters past ASCII, among them some a YAML 1.1 reader takes for a line break, the byte order mark, and
 * characters beyond the Basic Multilingual Plane.
 */
const arbTextChar: fc.Arbitrary<string> = fc.oneof(
  { arbitrary: fc.integer({ min: 0x20, max: 0x7e }).map((c) => String.fromCodePoint(c)), weight: 6 },
  { arbitrary: fc.constantFrom(" ", ":", "#", '"', "'", "\\", "|", "-", "&", "*", "!", "%", "@", "`"), weight: 2 },
  {
    arbitrary: fc.constantFrom("é", "≥", "∀", "名", "😀", "\u00a0", "\u2028", "\u2029", "\ufeff", "\ufffd", "\ufffe"),
    weight: 2,
  },
  {
    arbitrary: fc
      .integer({ min: 0xa0, max: 0x10ffff })
      .filter((c) => c < 0xd800 || c > 0xdfff)
      .map((c) => String.fromCodePoint(c)),
    weight: 1,
  },
);

/** The text of a label: up to {@link LABEL_LENGTH} characters, past ASCII, often near the limit. */
export const arbLabelText: fc.Arbitrary<string> = fc.oneof(
  fc.string({ unit: arbTextChar, maxLength: LABEL_LENGTH }),
  fc.string({ unit: arbTextChar, minLength: LABEL_LENGTH - 2, maxLength: LABEL_LENGTH }),
);

/**
 * The text of a description: lines, some empty, some with leading or trailing spaces, with none, one or several
 * line feeds at the end, so that a printer writes some as literal block scalars and some quoted.
 */
export const arbDescriptionText: fc.Arbitrary<string> = fc
  .tuple(
    fc.array(
      fc.oneof(
        fc.string({ unit: arbTextChar, maxLength: 30 }),
        fc.constant(""),
        fc.string({ unit: arbTextChar, maxLength: 6 }).map((t) => `  ${t}`),
      ),
      { maxLength: 5 },
    ),
    fc.nat({ max: 3 }),
  )
  .map(([lines, ends]) => lines.join("\n") + "\n".repeat(ends));

function parsed<T>(r: T | { readonly fault: string }): T {
  if (typeof r === "object" && r !== null && "fault" in r) throw new Error(r.fault);
  return r as T;
}

/** A label, by {@link arbLabelText}. */
export const arbLabel: fc.Arbitrary<Label> = arbLabelText.map((t) => parsed(Label.parse(t)));

/** A description, by {@link arbDescriptionText}. */
export const arbDescription: fc.Arbitrary<Description> = arbDescriptionText.map((t) => parsed(Description.parse(t)));

/** A control character: the line feed among them, which a description may hold and a label may not. */
export const arbControl: fc.Arbitrary<string> = fc.oneof(
  fc.constantFrom("\n", "\t", "\r", "\u0000", "\u007f", "\u0085", "\u009f"),
  fc
    .integer({ min: 0, max: 0x9f })
    .filter(isControl)
    .map((c) => String.fromCodePoint(c)),
);

/** A text that breaks the label rule: past {@link LABEL_LENGTH} characters, or with a control character. */
export const arbBadLabelText: fc.Arbitrary<string> = fc.oneof(
  fc.string({ unit: arbTextChar, minLength: LABEL_LENGTH + 1, maxLength: LABEL_LENGTH + 20 }),
  fc.tuple(arbLabelText, arbControl, fc.nat()).map(([t, c, i]) => {
    const cs = [...t];
    const at = i % (cs.length + 1);
    return [...cs.slice(0, at), c, ...cs.slice(at)].join("");
  }),
);

/** A text that breaks the description rule: a control character other than the line feed. */
export const arbBadDescriptionText: fc.Arbitrary<string> = fc
  .tuple(
    arbDescriptionText,
    arbControl.filter((c) => c !== "\n"),
    fc.nat(),
  )
  .map(([t, c, i]) => {
    const cs = [...t];
    const at = i % (cs.length + 1);
    return [...cs.slice(0, at), c, ...cs.slice(at)].join("");
  });

const arbContract: fc.Arbitrary<ContractTree> = fc
  .record({
    name: fc.option(fc.constantFrom(...NAMES), { nil: undefined }),
    label: fc.option(arbLabel, { nil: undefined }),
    description: fc.option(arbDescription, { nil: undefined }),
    params: fc.option(arbEntries(arbMembershipTree), { nil: undefined }),
    forSome: arbEntries(arbMembershipTree),
    let: arbEntries(arbLet, 2),
    rules: arbEntries(arbExpr, 2),
    requires: arbEntries(arbRequires, 2),
    accepts: arbEntries(arbDims, 2).filter((a) => a.length > 0),
    yields: arbEntries(arbDims, 2),
  })
  .map(
    ({ name, label, description, ...rest }): ContractTree => ({
      ...(name === undefined ? {} : { name: at(name) }),
      ...(label === undefined ? {} : { label: at(label) }),
      ...(description === undefined ? {} : { description: at(description) }),
      ...rest,
    }),
  );

const arbInvocation: fc.Arbitrary<InvocationTree> = fc
  .record(
    { instance: fc.constantFrom(...NAMES), shapes: arbEntries(fc.array(arbRat.map(at), { maxLength: 3 }), 2) },
    {
      requiredKeys: ["shapes"],
    },
  )
  .map((i) =>
    i.instance === undefined ? { at: "", shapes: i.shapes } : { at: "", instance: at(i.instance), shapes: i.shapes },
  );

const str = (value: string): YNode => ({ kind: "str", value });

/** A YAML value that is a number where a case gives one: an integer, or a number atom, quoted. */
const arbNumberNode: fc.Arbitrary<YNode> = fc.oneof(
  fc.bigInt({ min: -9n, max: 9n }).map((value): YNode => ({ kind: "int", value })),
  fc.constantFrom("4", "3/2", "-6/4").map(str),
);

/** A YAML value that is not a number where a case gives one, or one past the bound. */
const arbNotNumberNode: fc.Arbitrary<YNode> = fc.constantFrom<YNode>(
  str("two"),
  str("1/0"),
  str("9007199254740992"),
  { kind: "null" },
  { kind: "bool", value: true },
  { kind: "float", text: "1.5" },
  { kind: "seq", items: [{ kind: "int", value: 1n }] },
);

/**
 * An instance's YAML value that read finds problems in, as written: a value that is not a map, or a map with a key
 * that is not a name or a value that is not a number, among numbers, some quoted.
 */
const arbWrittenInstance: fc.Arbitrary<YNode> = fc.oneof(
  fc.constantFrom<YNode>({ kind: "null" }, { kind: "int", value: 5n }, str("k"), { kind: "seq", items: [] }),
  fc
    .tuple(
      fc.uniqueArray(fc.constantFrom(...NAMES), { maxLength: 3 }),
      fc.oneof(
        arbNotNumberNode.map((value) => ({ key: str("k"), text: "k", value })),
        arbNumberNode.map((value) => ({ key: { kind: "int", value: 7n } as YNode, text: "7", value })),
      ),
      fc.array(arbNumberNode, { minLength: 3, maxLength: 3 }),
      fc.nat({ max: 3 }),
    )
    .map(([names, bad, values, i]): YNode => {
      const good = names.map((n, j) => ({ key: str(n), text: n, value: values[j] as YNode }));
      return { kind: "map", entries: [...good.slice(0, i), bad, ...good.slice(i)] };
    }),
);

/** An instance as read gives it: its values, or its YAML value as written, with problems that read finds again. */
const arbInstanceTree: fc.Arbitrary<InstanceTree> = fc.oneof(
  { arbitrary: arbEntries(arbRat.map(at)).map((values): InstanceTree => ({ ok: true, values })), weight: 3 },
  { arbitrary: arbWrittenInstance.map((written): InstanceTree => ({ ok: false, written, problems: [] })), weight: 1 },
);

/**
 * Any tree that read can give, with its paths left empty: a contract's name, label and description, or none, and
 * names, keys and memberships of every form read accepts,
 * whatever resolve would make of them, and instances with problems of their own, kept as written, with their
 * problems left out. Reading its printed text gives the same tree, with its paths and an invalid instance's
 * problems.
 */
export const arbCaseTree: fc.Arbitrary<CaseTree> = fc.record({
  contract: arbContract,
  instances: fc.option(arbEntries(arbInstanceTree), { nil: undefined }),
  invocations: arbEntries(arbInvocation, 2),
});

const VARIABLES = ["h", "w", "c"] as const;
const PARAMS = ["p", "q"] as const;
const MEMBERSHIPS = [
  "{domain: int}",
  "{domain: int, ge: 1}",
  "{domain: int_ge_1}",
  "{domain: rat}",
  "{domain: rat, ne: 0}",
  "{domain: int, ge: 1, mod: 2}",
  "{domain: int, mod: 3, rem: 1}",
];

/** Expressions' text over `names`, values (`e`) and relations (`r`), each operator at an arity it takes. */
function arbTexts(names: readonly string[]): { e: fc.Arbitrary<string>; r: fc.Arbitrary<string> } {
  const leaf = fc.oneof(
    { arbitrary: fc.constantFrom(...names), weight: 4 },
    { arbitrary: fc.integer({ min: -3, max: 9 }).map(String), weight: 4 },
    { arbitrary: fc.constantFrom("1/2", "3/2"), weight: 2 },
    // Numbers near the bound, and near its square root, so that some values pass it.
    {
      arbitrary: fc.constantFrom("94906266", "4503599627370496", "-9007199254740991", "1/9007199254740991"),
      weight: 1,
    },
  );
  return fc.letrec<{ e: string; r: string }>((tie) => ({
    e: fc.oneof(
      { depthSize: "small", withCrossShrink: true },
      leaf,
      fc
        .tuple(fc.constantFrom("$add", "$mul", "$min", "$max"), fc.array(tie("e"), { minLength: 2, maxLength: 3 }))
        .map(([op, args]) => `[${op}, ${args.join(", ")}]`),
      fc
        .tuple(fc.constantFrom("$sub", "$ratio", "$div", "$mod"), tie("e"), tie("e"))
        .map(([op, a, b]) => `[${op}, ${a}, ${b}]`),
      fc.tuple(fc.constantFrom("$neg", "$abs", "$floor", "$ceil"), tie("e")).map(([op, a]) => `[${op}, ${a}]`),
      fc.tuple(tie("e"), fc.integer({ min: -2, max: 3 })).map(([a, k]) => `[$pow, ${a}, ${k}]`),
      // An exponent that isn't a constant, so that the base's guard, [$lt, k, 0], is not decided at resolve.
      fc.tuple(tie("e"), tie("e")).map(([a, k]) => `[$pow, ${a}, ${k}]`),
      fc
        .tuple(tie("r"), fc.array(tie("e"), { maxLength: 2 }))
        .map(([r, branches]) => `[$if, ${[r, ...branches].join(", ")}]`),
    ),
    r: fc.tuple(fc.constantFrom(...RELATIONS), tie("e"), tie("e")).map(([rel, a, b]) => `[${rel}, ${a}, ${b}]`),
  }));
}

function arbRelationText(names: readonly string[]): fc.Arbitrary<string> {
  return arbTexts(names).r;
}

/**
 * The text of a case that is likely to be valid: parameters, variables, each public or internal as written or by
 * default, syms in `let` order, rules, a declared
 * requirement with guards, one or two accepted shapes, the second often with no dims, and a yielded shape over
 * them, and instances and invocations that give what they must. Its `$if`s and its powers with an exponent that is
 * not a constant give requirements under guards of every kind. Some of its numbers are near the bound, so some
 * values pass it, at every binding time.
 * Its expressions use every operator, so resolve may still refuse one: filter on resolve.
 */
export const arbCaseText: fc.Arbitrary<string> = fc
  .record({
    params: fc.subarray([...PARAMS]),
    vars: fc.subarray([...VARIABLES], { minLength: 1 }),
    symCount: fc.integer({ min: 0, max: 2 }),
  })
  .chain(({ params, vars, symCount }) => {
    const syms = ["s0", "s1"].slice(0, symCount);
    const scope = (i: number) => [...params, ...vars, ...syms.slice(0, i)];
    const all = [...params, ...vars, ...syms];
    const value = (names: readonly string[]) => arbTexts(names).e;
    return fc
      .record({
        params: fc.tuple(...params.map(() => fc.constantFrom(...MEMBERSHIPS))),
        vars: fc.tuple(...vars.map(() => fc.constantFrom(...MEMBERSHIPS))),
        // Each variable's `witness`: by default, or written either way.
        witness: fc.tuple(...vars.map(() => fc.constantFrom("", "public", "internal"))),
        syms: fc.tuple(...syms.map((_, i) => fc.tuple(value(scope(i)), fc.option(fc.constantFrom(...MEMBERSHIPS))))),
        rules: fc.array(arbRelationText(all), { maxLength: 2 }),
        requires: fc.option(fc.tuple(value(all), fc.array(arbRelationText(all), { maxLength: 1 }))),
        // Each variable read directly, most often, so that L0 solves many of them.
        accepts: fc
          .tuple(
            fc.oneof(
              { arbitrary: fc.constant([...vars]), weight: 3 },
              { arbitrary: fc.shuffledSubarray([...vars]), weight: 1 },
            ),
            fc.array(value(all), { maxLength: 1 }),
          )
          .map(([direct, more]) => (direct.length + more.length > 0 ? [...direct, ...more] : [...vars])),
        // A second accepted shape, written after `x` though its name sorts first, often with no dims.
        second: fc.option(fc.array(value(all), { maxLength: 2 })),
        yields: fc.array(value(all), { maxLength: 2 }),
        instanceValues: fc.tuple(...params.map(() => fc.integer({ min: -1, max: 4 }))),
        invocations: fc.array(fc.array(fc.integer({ min: 0, max: 9 }), { minLength: 4, maxLength: 4 }), {
          maxLength: 2,
        }),
      })
      .map((g) => {
        const lines = ["contract:"];
        if (params.length > 0) {
          lines.push("  params:");
          for (const [i, p] of params.entries()) lines.push(`    ${p}: ${g.params[i]}`);
        }
        lines.push("  for_some:");
        vars.forEach((v, i) => {
          const m = g.vars[i] as string;
          const w = g.witness[i] as string;
          lines.push(`    ${v}: ${w === "" ? m : m.replace("}", `, witness: ${w}}`)}`);
        });
        if (syms.length > 0) {
          lines.push("  let:");
          syms.forEach((s, i) => {
            const [be, m] = g.syms[i] as [string, string | null];
            lines.push(m === null ? `    ${s}: ${be}` : `    ${s}: {be: ${be}, ${m.slice(1)}`);
          });
        }
        if (g.rules.length > 0) {
          lines.push("  rules:");
          for (const [i, r] of g.rules.entries()) lines.push(`    r${i}: ${r}`);
        }
        if (g.requires !== null) {
          const [term, when] = g.requires;
          lines.push(`  requires: {q: {term: ${term}, domain: int, when: [${when.join(", ")}]}}`);
        }
        const second = g.second === null ? "" : `, a: [${g.second.join(", ")}]`;
        lines.push(`  accepts: {x: [${g.accepts.join(", ")}]${second}}`);
        if (g.yields.length > 0) lines.push(`  yields: {y: [${g.yields.join(", ")}]}`);
        if (params.length > 0) {
          lines.push(`instances: {i: {${params.map((p, i) => `${p}: ${g.instanceValues[i]}`).join(", ")}}}`);
        }
        if (g.invocations.length > 0) {
          lines.push("invocations:");
          g.invocations.forEach((dims, i) => {
            const instance = params.length > 0 ? "instance: i, " : "";
            const a = g.second === null ? "" : `, a: [${dims.slice(0, g.second.length).reverse().join(", ")}]`;
            lines.push(`  c${i}: {${instance}shapes: {x: [${dims.slice(0, g.accepts.length).join(", ")}]${a}}}`);
          });
        }
        return `${lines.join("\n")}\n`;
      });
  });

/**
 * An expression's text that holds `target` exactly once, under up to three operators L1 inverts, with `leaves` for
 * the other operands: what L1 can invert for `target` once the leaves' variables are bound, when no other factor or
 * numerator is 0.
 */
function arbInvertible(target: string, leaves: fc.Arbitrary<string>): fc.Arbitrary<string> {
  const wrap = fc.tuple(fc.constantFrom("$add", "$sub", "$mul", "$ratio", "$neg"), fc.boolean(), leaves);
  return fc.array(wrap, { maxLength: 3 }).map((wraps) =>
    wraps.reduce((inner, [op, first, other]) => {
      if (op === "$neg") return `[$neg, ${inner}]`;
      return first ? `[${op}, ${inner}, ${other}]` : `[${op}, ${other}, ${inner}]`;
    }, target),
  );
}

/** A value one time in four, else `null`. */
function rarely<T>(arb: fc.Arbitrary<T>): fc.Arbitrary<T | null> {
  return fc.oneof({ arbitrary: fc.constant(null), weight: 3 }, { arbitrary: arb, weight: 1 });
}

/**
 * The text of a case that L1 is likely to solve: each variable, in a random order, defined by an accepted dim or
 * an equality rule that holds it once, under operators L1 inverts, from parameters, constants and the variables
 * before it, sometimes through a sym; sometimes a surplus dim over every variable, which is a check; sometimes a
 * yielded dim; an instance, and invocations with dims from 1 to 9. Its variables are mostly rationals, so that
 * many invocations are accepted. Its rules are written one to a line, under `  rules:`, so that a law may reorder
 * them.
 */
export const arbL1CaseText: fc.Arbitrary<string> = fc
  .record({
    params: fc.subarray([...PARAMS]),
    vars: fc.shuffledSubarray([...VARIABLES], { minLength: 1 }),
  })
  .chain(({ params, vars }) => {
    const leavesOf = (i: number) =>
      fc.oneof(
        { arbitrary: fc.constantFrom(...params, ...vars.slice(0, i), "2"), weight: 3 },
        { arbitrary: fc.integer({ min: -3, max: 5 }).map(String), weight: 2 },
        { arbitrary: fc.constantFrom("1/2", "-3/2"), weight: 1 },
      );
    const place = fc.constantFrom("dim", "dim", "rule", "sym");
    return fc
      .record({
        params: fc.tuple(
          ...params.map(() => fc.constantFrom("{domain: int}", "{domain: int, ge: 1}", "{domain: rat}")),
        ),
        vars: fc.tuple(
          ...vars.map(() =>
            fc.oneof({ arbitrary: fc.constant("{domain: rat}"), weight: 4 }, fc.constant("{domain: int}")),
          ),
        ),
        defs: fc.tuple(
          ...vars.map((v, i) =>
            fc.record({ expr: arbInvertible(v, leavesOf(i)), place, other: leavesOf(i), flip: fc.boolean() }),
          ),
        ),
        surplus: rarely(fc.constant(`[$add, ${vars.join(", ")}, 1]`)),
        yields: rarely(arbInvertible(vars[0] as string, leavesOf(vars.length))),
        instanceValues: fc.tuple(...params.map(() => fc.integer({ min: -1, max: 4 }))),
        invocations: fc.array(fc.array(fc.integer({ min: 1, max: 9 }), { minLength: 5, maxLength: 5 }), {
          minLength: 1,
          maxLength: 3,
        }),
      })
      .map((g) => {
        const dims: string[] = [];
        const lets: string[] = [];
        const rules: string[] = [];
        g.defs.forEach((d, i) => {
          if (d.place === "rule") {
            const sides = d.flip ? [d.other, d.expr] : [d.expr, d.other];
            rules.push(`    r${i}: [$eq, ${sides.join(", ")}]`);
          } else if (d.place === "sym") {
            lets.push(`    s${i}: ${d.expr}`);
            dims.push(`s${i}`);
          } else dims.push(d.expr);
        });
        if (g.surplus !== null) dims.push(g.surplus);
        // Every shape needs a dim: a surplus constant dim, a check, when every variable is defined by a rule.
        if (dims.length === 0) dims.push("1");
        const lines = ["contract:"];
        if (params.length > 0) {
          lines.push("  params:");
          for (const [i, p] of params.entries()) lines.push(`    ${p}: ${g.params[i]}`);
        }
        lines.push("  for_some:");
        for (const [i, v] of vars.entries()) lines.push(`    ${v}: ${g.vars[i]}`);
        if (lets.length > 0) lines.push("  let:", ...lets);
        if (rules.length > 0) lines.push("  rules:", ...rules);
        lines.push(`  accepts: {x: [${dims.join(", ")}]}`);
        if (g.yields !== null) lines.push(`  yields: {y: [${g.yields}]}`);
        if (params.length > 0) {
          lines.push(`instances: {i: {${params.map((p, i) => `${p}: ${g.instanceValues[i]}`).join(", ")}}}`);
        }
        lines.push("invocations:");
        g.invocations.forEach((given, i) => {
          const instance = params.length > 0 ? "instance: i, " : "";
          lines.push(`  c${i}: {${instance}shapes: {x: [${given.slice(0, dims.length).join(", ")}]}}`);
        });
        return `${lines.join("\n")}\n`;
      });
  });

/**
 * The text of a case that L2 is likely to solve: a variable read directly now and then, and the rest defined by a
 * system of affine equations, accepted dims and equality rules, sometimes through a sym, as many as the variables
 * they solve; each equation a sum over the solved variables, with coefficients from constants, parameters and the
 * variables read directly, among them a term over constants alone and a parameter written with a variable that
 * cancels, a repeated unknown, or a division by a constant now and then; sometimes a surplus dim,
 * a check; sometimes a yielded dim over every variable; an instance, and invocations with dims from 1 to 9. Its
 * variables are mostly rationals, so that many invocations are accepted.
 */
export const arbL2CaseText: fc.Arbitrary<string> = fc
  .record({
    params: fc.subarray([...PARAMS]),
    vars: fc.shuffledSubarray(["h", "w", "c", "n"], { minLength: 1, maxLength: 3 }),
    direct: fc.constantFrom(0, 1, 1),
  })
  .chain(({ params, vars, direct }) => {
    const read = vars.slice(0, Math.min(direct, vars.length - 1));
    const solved = vars.slice(read.length);
    const coef = fc.oneof(
      { arbitrary: fc.integer({ min: 1, max: 3 }).map(String), weight: 6 },
      { arbitrary: fc.integer({ min: -2, max: 0 }).map(String), weight: 1 },
      {
        arbitrary: fc.constantFrom(
          "1/2",
          "[$ratio, 3, 2]",
          "[$max, 1, 2]",
          ...params,
          ...params.map((p) => `[$add, ${p}, 1]`),
        ),
        weight: 2,
      },
      {
        arbitrary: fc.constantFrom(
          "2",
          ...read,
          ...read.map((v) => `[$sub, ${v}, 1]`),
          ...params.flatMap((p) => read.map((v) => `[$add, ${p}, [$sub, ${v}, ${v}]]`)),
        ),
        weight: 2,
      },
    );
    const term = fc.record({
      present: fc.oneof({ arbitrary: fc.constant(true), weight: 4 }, fc.constant(false)),
      coef,
      repeat: fc.oneof({ arbitrary: fc.constant(false), weight: 5 }, fc.constant(true)),
    });
    const equation = fc.record({
      terms: fc.tuple(...solved.map(() => term)),
      constant: fc.integer({ min: 0, max: 3 }),
      halve: fc.oneof({ arbitrary: fc.constant(false), weight: 5 }, fc.constant(true)),
      place: fc.constantFrom("dim", "dim", "dim", "rule", "sym"),
      other: fc.constantFrom("6", "9", ...read),
    });
    return fc
      .record({
        params: fc.tuple(
          ...params.map(() => fc.constantFrom("{domain: int}", "{domain: int, ge: 1}", "{domain: rat}")),
        ),
        vars: fc.tuple(
          ...vars.map(() =>
            fc.oneof({ arbitrary: fc.constant("{domain: rat}"), weight: 3 }, fc.constant("{domain: int}")),
          ),
        ),
        equations: fc.tuple(...solved.map(() => equation)),
        surplus: rarely(fc.constant(`[$add, ${vars.join(", ")}, 0]`)),
        yields: rarely(fc.constant(`[$add, ${vars.join(", ")}, 1]`)),
        instanceValues: fc.tuple(...params.map(() => fc.integer({ min: -1, max: 4 }))),
        invocations: fc.array(fc.array(fc.integer({ min: 1, max: 9 }), { minLength: 6, maxLength: 6 }), {
          minLength: 1,
          maxLength: 3,
        }),
      })
      .map((g) => {
        const dims: string[] = [...read];
        const lets: string[] = [];
        const rules: string[] = [];
        g.equations.forEach((e, i) => {
          const parts = e.terms.flatMap((t, j) => {
            const v = solved[j] as string;
            // The first variable is always present, so that each equation reads a solved variable.
            if (!t.present && j !== 0) return [];
            const base = t.coef === "1" ? v : `[$mul, ${t.coef}, ${v}]`;
            return [t.repeat ? `[$add, ${base}, ${v}]` : base];
          });
          const sum = `[$add, ${[...parts, String(e.constant)].join(", ")}]`;
          const expr = e.halve ? `[$ratio, ${sum}, 2]` : sum;
          if (e.place === "rule") rules.push(`    r${i}: [$eq, ${expr}, ${e.other}]`);
          else if (e.place === "sym") {
            lets.push(`    s${i}: ${expr}`);
            dims.push(`s${i}`);
          } else dims.push(expr);
        });
        if (g.surplus !== null) dims.push(g.surplus);
        if (dims.length === 0) dims.push("1");
        const lines = ["contract:"];
        if (params.length > 0) {
          lines.push("  params:");
          for (const [i, p] of params.entries()) lines.push(`    ${p}: ${g.params[i]}`);
        }
        lines.push("  for_some:");
        for (const [i, v] of vars.entries()) lines.push(`    ${v}: ${g.vars[i]}`);
        if (lets.length > 0) lines.push("  let:", ...lets);
        if (rules.length > 0) lines.push("  rules:", ...rules);
        lines.push(`  accepts: {x: [${dims.join(", ")}]}`);
        if (g.yields !== null) lines.push(`  yields: {y: [${g.yields}]}`);
        if (params.length > 0) {
          lines.push(`instances: {i: {${params.map((p, i) => `${p}: ${g.instanceValues[i]}`).join(", ")}}}`);
        }
        lines.push("invocations:");
        g.invocations.forEach((given, i) => {
          const instance = params.length > 0 ? "instance: i, " : "";
          lines.push(`  c${i}: {${instance}shapes: {x: [${given.slice(0, dims.length).join(", ")}]}}`);
        });
        return `${lines.join("\n")}\n`;
      });
  });

/** A given dim at an edge: outside the implicit membership of dims, or as large as the bound allows. */
const EDGE_DIMS = ["0", "-1", "9007199254740991", "4503599627370496"] as const;

/**
 * A case's text from `arb`, with up to two of its invocations' given dims replaced by an edge value
 * ({@link EDGE_DIMS}): a dim that fails the implicit membership of dims, and so taints what reads it, or one so large
 * that a value solved from it, or a node over it, is past the bound. An invocation is a line `  cN: {…shapes: {x:
 * […]}}`, as {@link arbL1CaseText} and {@link arbL2CaseText} write them.
 */
export function withEdgeDims(arb: fc.Arbitrary<string>): fc.Arbitrary<string> {
  const edit = fc.record({ line: fc.nat(), dim: fc.nat(), value: fc.constantFrom(...EDGE_DIMS) });
  return fc.tuple(arb, fc.array(edit, { maxLength: 2 })).map(([text, edits]) => {
    const lines = text.split("\n");
    const calls = lines.flatMap((l, i) => (/^ {2}c\d+: \{.*shapes: \{x: \[.*\]\}\}$/.test(l) ? [i] : []));
    for (const e of edits) {
      const i = calls[e.line % Math.max(calls.length, 1)];
      if (i === undefined) continue;
      lines[i] = (lines[i] as string).replace(/\[(.*)\]/, (_, dims: string) => {
        const ds = dims.split(", ");
        ds[e.dim % ds.length] = e.value;
        return `[${ds.join(", ")}]`;
      });
    }
    return lines.join("\n");
  });
}

/**
 * A case's text from `arb`, made to hold blocks over parameters that are often singular at instantiate: where it
 * has the parameter `p`, some constant coefficients `[$mul, 2, h]` become `[$mul, p, h]` or `[$mul, [$add, p, 1], h]`; its parameters'
 * memberships are widened to `{domain: int}`; and its instance's values are drawn again from -1, 0 and 1, the zeros
 * of those coefficients. It reads the lines {@link arbL2CaseText} writes: a parameter `    p: …`, a membership
 * `{domain: int, ge: 1}`, and an instance `instances: {i: {…}}`.
 */
export function withSingularBlocks(arb: fc.Arbitrary<string>): fc.Arbitrary<string> {
  const coef = fc.constantFrom(undefined, "p", "[$add, p, 1]");
  return fc
    .tuple(
      arb,
      fc.array(coef, { minLength: 6, maxLength: 6 }),
      fc.array(fc.constantFrom("-1", "0", "1"), { minLength: 4, maxLength: 4 }),
    )
    .map(([text, coefs, values]) => {
      let c = 0;
      let k = 0;
      const hasP = /^ {4}p: /m.test(text);
      const contract = hasP
        ? text.replace(/\[\$mul, [123], ([hwcn])\]/g, (whole, v: string) => {
            const by = coefs[c++ % coefs.length];
            return by === undefined ? whole : `[$mul, ${by}, ${v}]`;
          })
        : text;
      const wide = contract.replaceAll("{domain: int, ge: 1}", "{domain: int}");
      return wide.replace(/^instances: \{i: \{(.*)\}\}$/m, (_, entries: string) => {
        const next = entries
          .split(", ")
          .map((e) => `${e.slice(0, e.indexOf(":"))}: ${values[k++ % values.length]}`)
          .join(", ");
        return `instances: {i: {${next}}}`;
      });
    });
}

/**
 * The text of a case that L3 is likely to solve, or to find beyond it: each variable, in a random order, read
 * directly; or opened by a division of an expression over it, its divisor a constant, a fraction or a parameter, whose
 * quotient and remainder the dims give, as a `$div` and a `$mod`, a `$floor` and a `$mod` by 1, or a `$ceil` and a `$mod` of
 * the negation by 1, each remainder written as `[$add, [$mod, …], 1]` so that a dim can hold it; or its quotient given by an
 * equality rule; or in a block with its own quotient, `[$add, [$div, v, 4], [$mul, 2, v]]`; or inverted from a dim, with a division
 * of it as a check; or by its quotient alone, which leaves a stride family. Sometimes a surplus dim and a yielded dim
 * over divisions bound with their dividends; an instance, and invocations with dims from 1 to 9. Its rules are
 * written one to a line, under `  rules:`.
 */
export const arbL3CaseText: fc.Arbitrary<string> = fc
  .record({
    params: fc.subarray(["p"]),
    vars: fc.shuffledSubarray(["h", "w", "c"], { minLength: 1 }),
  })
  .chain(({ params, vars }) => {
    const style = fc.constantFrom(
      "direct",
      "pair",
      "pair",
      "$floor",
      "$ceil",
      "rule",
      "block",
      "inverted",
      "inverted",
      "stride",
    );
    const def = (i: number) =>
      fc.record({
        style: i === 0 ? style.filter((s) => s !== "stride") : style,
        divisor: fc.constantFrom("2", "3", "4", "1/2", ...params),
        coef: fc.constantFrom("1", "1", "2", "3"),
        other: fc.constantFrom("0", "1", "5", ...vars.slice(0, i), ...params),
        flip: fc.boolean(),
      });
    return fc
      .record({
        params: fc.tuple(...params.map(() => fc.constantFrom("{domain: int, ge: 1}", "{domain: int}"))),
        vars: fc.tuple(
          ...vars.map(() =>
            fc.oneof({ arbitrary: fc.constant("{domain: int}"), weight: 4 }, fc.constant("{domain: rat}")),
          ),
        ),
        defs: fc.tuple(...vars.map((_, i) => def(i))),
        surplus: rarely(fc.constantFrom("2", "3")),
        yields: rarely(fc.constantFrom("3", "1/3")),
        instanceValues: fc.tuple(...params.map(() => fc.integer({ min: -1, max: 4 }))),
        invocations: fc.array(fc.array(fc.integer({ min: 1, max: 9 }), { minLength: 8, maxLength: 8 }), {
          minLength: 1,
          maxLength: 3,
        }),
      })
      .map((g) => {
        const dims: string[] = [];
        const rules: string[] = [];
        g.defs.forEach((d, i) => {
          const v = vars[i] as string;
          const scaled = d.coef === "1" ? v : `[$mul, ${d.coef}, ${v}]`;
          const e = d.other === "0" ? scaled : `[$add, ${scaled}, ${d.other}]`;
          const pair = (q: string, r: string) => dims.push(...(d.flip ? [r, q] : [q, r]));
          switch (d.style) {
            case "direct":
              dims.push(v);
              break;
            case "pair":
              pair(`[$div, ${e}, ${d.divisor}]`, `[$add, [$mod, ${e}, ${d.divisor}], 1]`);
              break;
            case "$floor":
              pair(`[$floor, [$ratio, ${e}, 2]]`, `[$add, [$mod, [$ratio, ${e}, 2], 1], 1]`);
              break;
            case "$ceil":
              pair(`[$ceil, [$ratio, ${e}, 2]]`, `[$add, [$mod, [$neg, [$ratio, ${e}, 2]], 1], 1]`);
              break;
            case "rule":
              rules.push(`    r${i}: [$eq, [$div, ${e}, ${d.divisor}], ${d.other === "0" ? "2" : d.other}]`);
              dims.push(`[$add, [$mod, ${e}, ${d.divisor}], 1]`);
              break;
            case "block":
              pair(`[$add, [$div, ${v}, 4], [$mul, 2, ${v}]]`, `[$add, [$mod, ${v}, 4], 1]`);
              break;
            case "inverted":
              dims.push(e, `[$add, [$div, ${e}, ${d.divisor}], 1]`);
              break;
            case "stride":
              dims.push(`[$div, ${e}, ${d.divisor}]`);
              break;
          }
        });
        const sum = vars.length > 1 ? `[$add, ${vars.join(", ")}]` : (vars[0] as string);
        if (g.surplus !== null) dims.push(`[$add, [$div, ${sum}, ${g.surplus}], 1]`);
        if (dims.length === 0) dims.push("1");
        const lines = ["contract:"];
        if (params.length > 0) {
          lines.push("  params:");
          for (const [i, p] of params.entries()) lines.push(`    ${p}: ${g.params[i]}`);
        }
        lines.push("  for_some:");
        for (const [i, v] of vars.entries()) lines.push(`    ${v}: ${g.vars[i]}`);
        if (rules.length > 0) lines.push("  rules:", ...rules);
        lines.push(`  accepts: {x: [${dims.join(", ")}]}`);
        if (g.yields !== null) {
          lines.push(`  yields: {y: [[$add, [$mod, ${vars[0]}, ${g.yields}], [$ceil, [$ratio, ${sum}, 2]], 1]]}`);
        }
        if (params.length > 0) {
          lines.push(`instances: {i: {${params.map((p, i) => `${p}: ${g.instanceValues[i]}`).join(", ")}}}`);
        }
        lines.push("invocations:");
        g.invocations.forEach((given, i) => {
          const instance = params.length > 0 ? "instance: i, " : "";
          lines.push(`  c${i}: {${instance}shapes: {x: [${given.slice(0, dims.length).join(", ")}]}}`);
        });
        return `${lines.join("\n")}\n`;
      });
  });

/**
 * The text of a case that L4 is likely to split, solve, or find beyond it: each variable, in a random order, read
 * directly, inverted from a dim, or under a piecewise term over it: an `$abs` of its offset; a `$max` or a `$min` of two
 * multiples of it, each one-to-one; an `$if` whose condition reads a parameter, a variable before it, or the variable
 * itself; an `$abs` in an equality rule, from a variable before it; an `$abs` of a division's quotient, with its
 * remainder; or a `$max` with a constant, which leaves a case under-determined. Sometimes two more variables, `a` and
 * `b`, in a block under an `$if` over the first variable, with a coefficient that may be a parameter; sometimes a
 * surplus dim, a piecewise term over every variable, which is a check; sometimes a yielded dim. Its memberships
 * sometimes bound a variable above, so that one piece fails where another holds. An instance, and invocations with
 * dims from 1 to 9. Its rules are written one to a line, under `  rules:`.
 */
export const arbL4CaseText: fc.Arbitrary<string> = fc
  .record({
    params: fc.subarray(["p"]),
    vars: fc.shuffledSubarray(["h", "w", "c"], { minLength: 1 }),
    block: rarely(fc.constantFrom("2", "p")),
  })
  .chain(({ params, vars, block }) => {
    const style = fc.constantFrom(
      "direct",
      "inverted",
      "abs",
      "abs",
      "max",
      "min",
      "if",
      "if",
      "rule",
      "division",
      "drop",
    );
    const def = (i: number) =>
      fc.record({
        style,
        offset: fc.constantFrom("2", "3", "4", ...params),
        other: fc.constantFrom("3", ...vars.slice(0, i), ...params),
        cond: fc.constantFrom(...params, ...vars.slice(0, i + 1)),
      });
    return fc
      .record({
        params: fc.tuple(...params.map(() => fc.constantFrom("{domain: int, ge: 1}", "{domain: int}"))),
        vars: fc.tuple(
          ...vars.map(() =>
            fc.oneof(
              { arbitrary: fc.constant("{domain: int}"), weight: 2 },
              { arbitrary: fc.constant("{domain: int, ge: 1}"), weight: 2 },
              fc.constant("{domain: int, ge: 1, le: 6}"),
              fc.constant("{domain: rat}"),
            ),
          ),
        ),
        defs: fc.tuple(...vars.map((_, i) => def(i))),
        surplus: rarely(fc.constantFrom("$max", "$abs")),
        yields: rarely(fc.constantFrom("$min", "$if")),
        instanceValues: fc.tuple(...params.map(() => fc.integer({ min: -1, max: 3 }))),
        invocations: fc.array(fc.array(fc.integer({ min: 1, max: 9 }), { minLength: 10, maxLength: 10 }), {
          minLength: 1,
          maxLength: 3,
        }),
      })
      .map((g) => {
        const dims: string[] = [];
        const rules: string[] = [];
        g.defs.forEach((d, i) => {
          const v = vars[i] as string;
          switch (d.style) {
            case "direct":
              dims.push(v);
              break;
            case "inverted":
              dims.push(`[$add, ${v}, ${d.offset}]`);
              break;
            case "abs":
              dims.push(`[$abs, [$sub, ${v}, ${d.offset}]]`);
              break;
            case "max":
              dims.push(`[$max, [$mul, 2, ${v}], [$add, ${v}, ${d.offset}]]`);
              break;
            case "min":
              dims.push(`[$min, [$mul, 3, ${v}], [$add, ${v}, ${d.offset}]]`);
              break;
            case "if":
              dims.push(`[$if, [$gt, ${d.cond}, 2], [$add, ${v}, ${d.offset}], [$mul, 2, ${v}]]`);
              break;
            case "rule":
              rules.push(`    r${i}: [$eq, [$add, ${d.other}, 1], [$abs, [$sub, ${v}, 2]]]`);
              break;
            case "division":
              dims.push(`[$abs, [$sub, [$div, ${v}, 2], 1]]`, `[$add, [$mod, ${v}, 2], 1]`);
              break;
            case "drop":
              dims.push(`[$max, ${v}, 1]`);
              break;
          }
        });
        const all = block === null ? vars : [...vars, "a", "b"];
        if (block !== null) {
          const k = block === "p" && params.length === 0 ? "2" : block;
          dims.push(`[$if, [$gt, ${vars[0]}, 1], [$add, a, [$mul, ${k}, b]], [$add, a, b]]`, "[$sub, a, b]");
        }
        const sum = all.length > 1 ? `[$add, ${all.join(", ")}]` : (all[0] as string);
        if (g.surplus === "$max") dims.push(`[$max, ${sum}, 1]`);
        if (g.surplus === "$abs") dims.push(`[$add, [$abs, [$sub, ${all[0]}, ${all[all.length - 1]}]], 1]`);
        if (dims.length === 0) dims.push("1");
        const lines = ["contract:"];
        if (params.length > 0) {
          lines.push("  params:");
          for (const [i, p] of params.entries()) lines.push(`    ${p}: ${g.params[i]}`);
        }
        lines.push("  for_some:");
        for (const [i, v] of vars.entries()) lines.push(`    ${v}: ${g.vars[i]}`);
        if (block !== null) lines.push("    a: {domain: rat}", "    b: {domain: rat}");
        if (rules.length > 0) lines.push("  rules:", ...rules);
        lines.push(`  accepts: {x: [${dims.join(", ")}]}`);
        if (g.yields === "$min") lines.push(`  yields: {y: [[$min, ${sum}, 5]]}`);
        if (g.yields === "$if") lines.push(`  yields: {y: [[$if, [$gt, ${vars[0]}, 3], [$sub, ${vars[0]}, 3], 1]]}`);
        if (params.length > 0) {
          lines.push(`instances: {i: {${params.map((p, i) => `${p}: ${g.instanceValues[i]}`).join(", ")}}}`);
        }
        lines.push("invocations:");
        g.invocations.forEach((given, i) => {
          const instance = params.length > 0 ? "instance: i, " : "";
          lines.push(`  c${i}: {${instance}shapes: {x: [${given.slice(0, dims.length).join(", ")}]}}`);
        });
        return `${lines.join("\n")}\n`;
      });
  });

/**
 * The text of a case that L5 is likely to solve by roots and logs, or find beyond it: each variable, in a random
 * order, read directly; the base of a power, alone or under a sum, whose exponent is a constant (even, odd or
 * negative), the parameter `p` or a variable before it; the base of a square through a sym whose declared
 * membership gives its sign; the exponent of a power whose base is a constant (positive, negative, 1, or a fraction),
 * `p` or a variable before it; under a sum in an exponent; the base and the exponent at once, which is never
 * inverted; a cube under an `$abs`, which L4 splits; or a square in an equality rule, from a variable before it.
 * Its memberships give the bases a sign, of either kind, or none. Sometimes two more variables, `a` and `b`, in a
 * block whose coefficient is a power, constant or of `p`; sometimes a yielded power. An instance, and invocations
 * whose dims are often powers. Its rules are written one to a line, under `  rules:`, and its syms under `  let:`.
 */
export const arbL5CaseText: fc.Arbitrary<string> = fc
  .record({
    params: fc.subarray(["p"]),
    vars: fc.shuffledSubarray(["h", "w", "c"], { minLength: 1 }),
    block: rarely(fc.constantFrom("2", "p")),
  })
  .chain(({ params, vars, block }) => {
    const style = fc.constantFrom(
      "direct",
      "root",
      "root",
      "rootSum",
      "symRoot",
      "log",
      "log",
      "logSum",
      "twice",
      "abs",
      "rule",
    );
    const def = (i: number) =>
      fc.record({
        style,
        exponent: fc.constantFrom("2", "3", "-2", "-1", "0", ...params, ...vars.slice(0, i)),
        base: fc.constantFrom("2", "3", "-2", "1", "[$ratio, 1, 2]", ...params, ...vars.slice(0, i)),
        other: fc.constantFrom("6", ...vars.slice(0, i), ...params),
        symSign: fc.constantFrom("ge: 0", "le: 0"),
      });
    return fc
      .record({
        params: fc.tuple(...params.map(() => fc.constantFrom("{domain: int, ge: 1}", "{domain: int}"))),
        vars: fc.tuple(
          ...vars.map(() =>
            fc.oneof(
              { arbitrary: fc.constant("{domain: int}"), weight: 2 },
              { arbitrary: fc.constant("{domain: int, ge: 1}"), weight: 2 },
              fc.constant("{domain: int, le: -1}"),
              fc.constant("{domain: int, ge: 0}"),
              fc.constant("{domain: rat, gt: 0}"),
            ),
          ),
        ),
        defs: fc.tuple(...vars.map((_, i) => def(i))),
        yields: rarely(fc.constantFrom("square", "log")),
        instanceValues: fc.tuple(...params.map(() => fc.integer({ min: -2, max: 3 }))),
        invocations: fc.array(
          fc.array(fc.constantFrom(1, 2, 3, 4, 5, 8, 9, 16, 27, 32, 64, 81), { minLength: 10, maxLength: 10 }),
          { minLength: 1, maxLength: 3 },
        ),
      })
      .map((g) => {
        const dims: string[] = [];
        const rules: string[] = [];
        const lets: string[] = [];
        g.defs.forEach((d, i) => {
          const v = vars[i] as string;
          switch (d.style) {
            case "direct":
              dims.push(v);
              break;
            case "root":
              dims.push(`[$pow, ${v}, ${d.exponent}]`);
              break;
            case "rootSum":
              dims.push(`[$add, [$pow, ${v}, ${d.exponent}], 1]`);
              break;
            case "symRoot":
              lets.push(`    s${i}: {be: [$add, ${v}, 1], domain: int, ${d.symSign}}`);
              dims.push(`[$pow, s${i}, 2]`);
              break;
            case "log":
              dims.push(`[$pow, ${d.base}, ${v}]`);
              break;
            case "logSum":
              dims.push(`[$pow, 2, [$add, ${v}, 1]]`);
              break;
            case "twice":
              dims.push(`[$pow, ${v}, ${v}]`);
              break;
            case "abs":
              dims.push(`[$abs, [$sub, [$pow, ${v}, 3], 4]]`);
              break;
            case "rule":
              rules.push(`    r${i}: [$eq, [$pow, ${v}, 2], [$add, ${d.other}, 3]]`);
              break;
          }
        });
        const all = block === null ? vars : [...vars, "a", "b"];
        if (block !== null) {
          const k = block === "p" && params.length === 0 ? "2" : block;
          dims.push(`[$add, [$mul, [$pow, ${k}, 2], a], b]`, "[$sub, a, b]");
        }
        if (dims.length === 0) dims.push("1");
        const lines = ["contract:"];
        if (params.length > 0) {
          lines.push("  params:");
          for (const [i, p] of params.entries()) lines.push(`    ${p}: ${g.params[i]}`);
        }
        lines.push("  for_some:");
        for (const [i, v] of vars.entries()) lines.push(`    ${v}: ${g.vars[i]}`);
        if (block !== null) lines.push("    a: {domain: rat}", "    b: {domain: rat}");
        if (lets.length > 0) lines.push("  let:", ...lets);
        if (rules.length > 0) lines.push("  rules:", ...rules);
        lines.push(`  accepts: {x: [${dims.join(", ")}]}`);
        if (g.yields === "square") lines.push(`  yields: {y: [[$pow, ${all[0]}, 2]]}`);
        if (g.yields === "log") lines.push(`  yields: {y: [[$pow, 2, [$abs, ${all[0]}]]]}`);
        if (params.length > 0) {
          lines.push(`instances: {i: {${params.map((p, i) => `${p}: ${g.instanceValues[i]}`).join(", ")}}}`);
        }
        lines.push("invocations:");
        g.invocations.forEach((given, i) => {
          const instance = params.length > 0 ? "instance: i, " : "";
          lines.push(`  c${i}: {${instance}shapes: {x: [${given.slice(0, dims.length).join(", ")}]}}`);
        });
        return `${lines.join("\n")}\n`;
      });
  });

/**
 * The text of a case that L4 and L5 solve by different ways, as conformance/levels/l4/undecided_case/ does: a split that
 * binds `c` in each case, by an `$abs`, a `$max` or an `$if`; then `h` two ways, by a power that L5 inverts, a root
 * whose exponent is `c` or `c + b`, or a log whose base is `c + b`, and by a product, `h · (c + d)`, or a `$ratio`
 * with `h` in its numerator or its divisor, plus `e · c`, which L4 inverts. Which comes first in path order is
 * random, so L5 takes either way. `h`'s membership gives it a sign, or none. No invocations: a law gives the shapes.
 */
export const arbTwoWaysCaseText: fc.Arbitrary<string> = fc
  .record({
    h: fc.constantFrom("{domain: int, ge: 1}", "{domain: int}", "{domain: rat, gt: 0}", "{domain: int, ge: 0}"),
    split: fc.constantFrom("abs", "max", "if"),
    a: fc.integer({ min: -3, max: 3 }),
    power: fc.constantFrom("root", "rootShift", "log"),
    b: fc.integer({ min: -2, max: 2 }),
    product: fc.constantFrom("mul", "mul", "ratioNumerator", "ratioDivisor"),
    d: fc.integer({ min: -4, max: 4 }),
    e: fc.integer({ min: -3, max: 3 }),
    f: fc.integer({ min: 0, max: 12 }),
    powerFirst: fc.boolean(),
  })
  .map((g) => {
    const shift = (b: number) => (b === 0 ? "c" : `[$add, c, ${b}]`);
    const split = {
      abs: `[$abs, ${shift(g.a)}]`,
      max: `[$max, ${shift(g.a)}, [$neg, c]]`,
      if: `[$if, [$gt, c, ${g.a}], [$add, c, 4], [$neg, c]]`,
    }[g.split];
    const power = {
      root: "[$pow, h, c]",
      rootShift: `[$pow, h, ${shift(g.b)}]`,
      log: `[$pow, ${shift(g.b === 0 ? 2 : g.b)}, h]`,
    }[g.power];
    const factor = shift(g.d);
    const product = {
      mul: `[$mul, h, ${factor}]`,
      ratioNumerator: `[$ratio, h, ${factor}]`,
      ratioDivisor: `[$ratio, ${factor}, h]`,
    }[g.product];
    const linear = `[$add, ${product}, [$mul, ${g.e}, c], ${g.f}]`;
    const dims = g.powerFirst ? [split, power, linear] : [split, linear, power];
    return `contract:\n  for_some:\n    c: {domain: int}\n    h: ${g.h}\n  accepts:\n    x: [${dims.join(", ")}]\n`;
  });

/**
 * The text of a case that `latent` seals (spec/levels.md, `latent`): a public `b`, read directly; internal variables
 * `g0` to `g3`, with memberships that sealed products and affine nodes decide, and some they don't; one or two
 * nodes over them, each a product, a sum, an affine node with constant coefficients of either sign, or a product
 * with a constant factor, written in a dim, through a sym, or sealed by an equality rule from `b` or the parameter
 * `p`. Nodes may share variables. Sometimes an `$abs` over a public `w`, which L4 splits first; sometimes a yield
 * over a node, or one that reads an internal variable directly, which escapes. An instance, and invocations with
 * small dims.
 */
export const arbLatentCaseText: fc.Arbitrary<string> = fc
  .record({
    param: fc.boolean(),
    memberships: fc.tuple(
      ...[0, 1, 2, 3].map(() =>
        fc.oneof(
          { arbitrary: fc.constant("{domain: int, ge: 1}"), weight: 12 },
          fc.constant("{domain: int, gt: 0}"),
          fc.constant("{domain: rat, gt: 0}"),
          fc.constant("{domain: int}"),
          fc.constant("{domain: int, ge: 0}"),
          fc.constant("{domain: int, le: 4}"),
          fc.constant("{domain: int, ge: 1, le: 3}"),
          fc.constant("{domain: int, ge: 2, mod: 2}"),
        ),
      ),
    ),
    nodes: fc
      .array(
        fc.record({
          style: fc.constantFrom("product", "product", "product", "sum", "affine", "affine", "scaled"),
          vars: fc.uniqueArray(fc.constantFrom("g0", "g1", "g2", "g3"), { minLength: 2, maxLength: 3 }),
          coefficients: fc.array(fc.constantFrom(1, 2, 3, 5, 4, 6, -1, -2), { minLength: 3, maxLength: 3 }),
          constant: fc.integer({ min: -3, max: 3 }),
          place: fc.constantFrom("dim", "dim", "sym", "rule", "param"),
        }),
        { minLength: 1, maxLength: 2 },
      )
      .map((ns) => (ns.length === 2 && ns[0]?.style === "affine" ? ns.slice(0, 1) : ns)),
    split: rarely(fc.constant(true)),
    yields: rarely(fc.constantFrom("node", "escape")),
    p: fc.integer({ min: -1, max: 12 }),
    invocations: fc.array(fc.array(fc.integer({ min: 1, max: 20 }), { minLength: 4, maxLength: 4 }), {
      minLength: 1,
      maxLength: 3,
    }),
  })
  .map((g) => {
    const dims = ["b"];
    const lets: string[] = [];
    const rules: string[] = [];
    const used = new Set<string>();
    const names: string[] = [];
    g.nodes.forEach((n, i) => {
      for (const v of n.vars) used.add(v);
      const c = (j: number) => n.coefficients[j] ?? 1;
      const term = {
        product: `[$mul, ${n.vars.join(", ")}]`,
        sum: `[$add, ${n.vars.join(", ")}]`,
        affine: `[$add, ${n.vars.map((v, j) => `[$mul, ${c(j)}, ${v}]`).join(", ")}, ${n.constant}]`,
        scaled: `[$mul, 2, ${n.vars.join(", ")}]`,
      }[n.style];
      const place = n.place === "param" && !g.param ? "rule" : n.place;
      const name = place === "dim" ? term : `n${i}`;
      if (place !== "dim") lets.push(`    n${i}: ${term}`);
      names.push(name);
      if (place === "dim" || place === "sym") dims.push(name);
      if (place === "rule") rules.push(`    r${i}: [$eq, n${i}, [$sub, b, 3]]`);
      if (place === "param") rules.push(`    r${i}: [$eq, n${i}, p]`);
    });
    if (g.split !== null) dims.push("[$abs, [$sub, w, 4]]");
    const lines = ["contract:"];
    if (g.param) lines.push("  params:", "    p: {domain: int}");
    lines.push("  for_some:", "    b: {domain: int}");
    if (g.split !== null) lines.push("    w: {domain: int}");
    for (const [i, v] of ["g0", "g1", "g2", "g3"].entries()) {
      if (!used.has(v)) continue;
      const m = g.memberships[i] as string;
      lines.push(`    ${v}: ${m.slice(0, -1)}, witness: internal}`);
    }
    if (lets.length > 0) lines.push("  let:", ...lets);
    if (rules.length > 0) lines.push("  rules:", ...rules);
    lines.push(`  accepts: {x: [${dims.join(", ")}]}`);
    const first = names[0] as string;
    if (g.yields === "node") lines.push(`  yields: {y: [[$add, ${first}, b]]}`);
    if (g.yields === "escape") lines.push(`  yields: {y: [[$add, ${[...used][0]}, b]]}`);
    if (g.param) lines.push(`instances: {i: {p: ${g.p}}}`);
    lines.push("invocations:");
    g.invocations.forEach((given, i) => {
      const instance = g.param ? "instance: i, " : "";
      lines.push(`  c${i}: {${instance}shapes: {x: [${given.slice(0, dims.length).join(", ")}]}}`);
    });
    return `${lines.join("\n")}\n`;
  });

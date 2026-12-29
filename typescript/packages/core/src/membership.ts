/**
 * Memberships (spec/format.md, Membership): a class, `int` or `rat` with an optional residue class, and a range in
 * it. Parameters, variables, syms, dims and the operators' operands each take one.
 *
 * A {@link Membership} is always well formed: its one constructor, {@link Membership.make}, refuses a residue on
 * `rat`, a `mod` below 1 and a `rem` outside `[0, mod)`. Resolve reports those as `membership_form` problems before
 * it makes one. Its excluded values, `ne`, are an {@link Excluded}: a non-empty set of values, kept in increasing
 * order. The cover rule of spec/stages.md (prune) is {@link Membership.within}.
 *
 * @module
 */
import { Rat } from "./rational.js";

/** A membership's class. */
export type Domain = "int" | "rat";

/** A bound: inclusive (`ge`, `le`) or exclusive (`gt`, `lt`). */
export interface Bound {
  /** Whether the bound is exclusive. */
  readonly strict: boolean;
  /** The bound's value. */
  readonly value: Rat;
}

/** A residue class: the integers `rem` modulo `mod`. */
export interface Residue {
  /** The modulus, at least 1. */
  readonly mod: bigint;
  /** The residue, in `[0, mod)`. */
  readonly rem: bigint;
}

/**
 * The values a membership excludes, its `ne`: at least one, distinct, in increasing order. Its one constructor,
 * {@link Excluded.make}, refuses any other list.
 *
 * @example
 * ```ts
 * const e = Excluded.make([Rat.of(2n), Rat.of(3n)]);
 * e.has(Rat.of(3n)); // true
 * e.data(); // [2, 3]
 * Excluded.make([Rat.ZERO]).data(); // 0
 * ```
 */
export class Excluded {
  /** The values, at least one, in strictly increasing order. */
  readonly values: readonly Rat[];

  private constructor(values: readonly Rat[]) {
    if (values.length === 0) throw new RangeError("ne excludes at least one value");
    for (let i = 1; i < values.length; i++) {
      if ((values[i - 1] as Rat).compare(values[i] as Rat) >= 0) throw new RangeError("ne is in increasing order");
    }
    this.values = values;
  }

  /** The set of `values`. Throws a `RangeError` when they are none, or not in strictly increasing order. */
  static make(values: readonly Rat[]): Excluded {
    return new Excluded([...values]);
  }

  /** Whether `v` is excluded. */
  has(v: Rat): boolean {
    return this.values.some((x) => x.equals(v));
  }

  /** The set as a result writes it: a number when it holds one value, a list when several. */
  data(): Rat | readonly Rat[] {
    return this.values.length === 1 ? (this.values[0] as Rat) : this.values;
  }
}

/** The parts of a membership, as {@link Membership.make} takes them. */
export interface MembershipParts {
  /** The class. */
  readonly domain: Domain;
  /** The lower bound, if any. */
  readonly lower?: Bound | undefined;
  /** The upper bound, if any. */
  readonly upper?: Bound | undefined;
  /** The excluded values, if any. */
  readonly ne?: Excluded | undefined;
  /** The residue class, if any: only with `int`. */
  readonly residue?: Residue | undefined;
}

/**
 * A membership written as data, in the result's form: keys in the format's order, numbers as rationals, and `ne` a
 * number when it excludes one value, a list when several.
 */
export type MembershipData = { readonly domain: Domain } & { readonly [key in Exclude<MembershipKey, "ne">]?: Rat } & {
  readonly ne?: Rat | readonly Rat[];
};

/** The keys a membership may hold, beside `domain`. */
export type MembershipKey = "ge" | "gt" | "le" | "lt" | "ne" | "mod" | "rem";

function floorMod(a: bigint, m: bigint): bigint {
  const r = a % m;
  return r < 0n ? r + m : r;
}

/**
 * A well-formed membership.
 *
 * @example
 * ```ts
 * const m = Membership.make({ domain: "int", lower: { strict: false, value: Rat.of(1n) } });
 * m.contains(Rat.of(3n)); // true
 * m.contains(Rat.of(3n, 2n)); // false
 * m.within(Membership.RAT_NE_0); // true: every integer >= 1 is a nonzero rational
 * ```
 */
export class Membership {
  /** The class. */
  readonly domain: Domain;
  /** The lower bound, if any. */
  readonly lower: Bound | undefined;
  /** The upper bound, if any. */
  readonly upper: Bound | undefined;
  /** The excluded values, if any. */
  readonly ne: Excluded | undefined;
  /** The residue class, if any. */
  readonly residue: Residue | undefined;

  private constructor(p: MembershipParts) {
    this.domain = p.domain;
    this.lower = p.lower;
    this.upper = p.upper;
    this.ne = p.ne;
    this.residue = p.residue;
  }

  /** Makes a membership. Throws a `RangeError` for parts that break the membership's own rules. */
  static make(p: MembershipParts): Membership {
    if (p.residue !== undefined) {
      if (p.domain !== "int") throw new RangeError("a residue class needs domain int");
      if (p.residue.mod < 1n) throw new RangeError("mod is at least 1");
      if (p.residue.rem < 0n || p.residue.rem >= p.residue.mod) throw new RangeError("rem is in [0, mod)");
    }
    return new Membership(p);
  }

  /** `{domain: int, ge: 1}`: ℤ ∩ [1, ∞), the implicit membership of dims. */
  static readonly INT_GE_1: Membership = new Membership({ domain: "int", lower: { strict: false, value: Rat.ONE } });
  /** `{domain: rat, ne: 0}`: the divisor of `$ratio`. */
  static readonly RAT_NE_0: Membership = new Membership({ domain: "rat", ne: Excluded.make([Rat.ZERO]) });
  /** `{domain: rat, gt: 0}`: the divisor of `$div` and `$mod`. */
  static readonly RAT_GT_0: Membership = new Membership({ domain: "rat", lower: { strict: true, value: Rat.ZERO } });
  /** `{domain: int}`: the exponent of `$pow`. */
  static readonly INT: Membership = new Membership({ domain: "int" });
  /** `{domain: int, ne: 0}`: the exponent of a root whose base's sign is known (spec/levels.md, L5). */
  static readonly INT_NE_0: Membership = new Membership({ domain: "int", ne: Excluded.make([Rat.ZERO]) });
  /** `{domain: int, mod: 2, rem: 1}`: the exponent of a root whose base's sign isn't known (spec/levels.md, L5). */
  static readonly INT_ODD: Membership = new Membership({ domain: "int", residue: { mod: 2n, rem: 1n } });
  /** `{domain: rat, gt: 0, ne: 1}`: the base of a log (spec/levels.md, L5). */
  static readonly RAT_GT_0_NE_1: Membership = new Membership({
    domain: "rat",
    lower: { strict: true, value: Rat.ZERO },
    ne: Excluded.make([Rat.ONE]),
  });

  /**
   * The named classes of spec/format.md, each with what it is short for.
   *
   * @example
   * ```ts
   * Membership.NAMED.get("int_ge_1")?.data(); // { domain: "int", ge: 1 }
   * ```
   */
  static readonly NAMED: ReadonlyMap<string, Membership> = new Map([
    ["int_ge_1", Membership.INT_GE_1],
    ["int_ge_0", new Membership({ domain: "int", lower: { strict: false, value: Rat.ZERO } })],
    ["int_ne_0", Membership.INT_NE_0],
    ["rat_gt_0", Membership.RAT_GT_0],
    ["rat_ge_0", new Membership({ domain: "rat", lower: { strict: false, value: Rat.ZERO } })],
    ["rat_ne_0", Membership.RAT_NE_0],
  ]);

  /** Whether a value is a member. */
  contains(v: Rat): boolean {
    if ((this.domain === "int" || this.residue !== undefined) && !v.isInteger()) return false;
    if (this.lower !== undefined) {
      const c = v.compare(this.lower.value);
      if (c < 0 || (c === 0 && this.lower.strict)) return false;
    }
    if (this.upper !== undefined) {
      const c = v.compare(this.upper.value);
      if (c > 0 || (c === 0 && this.upper.strict)) return false;
    }
    if (this.ne?.has(v)) return false;
    if (this.residue !== undefined && floorMod(v.num - this.residue.rem, this.residue.mod) !== 0n) return false;
    return true;
  }

  /**
   * Whether this membership lies within `b`, key by key, by the cover rule's table (spec/stages.md, prune). The
   * rule is not complete: `{domain: int, gt: 0}` is not within `{domain: int, ge: 1}`, though the two hold the
   * same values.
   *
   * @example
   * ```ts
   * const gt0 = Membership.make({ domain: "int", lower: { strict: true, value: Rat.ZERO } });
   * gt0.within(Membership.INT_GE_1); // false
   * ```
   */
  within(b: Membership): boolean {
    if (b.domain === "int" && this.domain !== "int") return false;
    if (b.lower !== undefined) {
      const a = this.lower;
      if (a === undefined) return false;
      const c = a.value.compare(b.lower.value);
      // B `ge q`: A `ge p` or `gt p` with p >= q. B `gt q`: A `gt p` with p >= q, or `ge p` with p > q.
      if (!(c > 0 || (c === 0 && (a.strict || !b.lower.strict)))) return false;
    }
    if (b.upper !== undefined) {
      const a = this.upper;
      if (a === undefined) return false;
      const c = a.value.compare(b.upper.value);
      if (!(c < 0 || (c === 0 && (a.strict || !b.upper.strict)))) return false;
    }
    // B `ne: q`, or q in its list: no member q.
    if (b.ne?.values.some((q) => this.contains(q))) return false;
    if (b.residue !== undefined) {
      const a = this.residue;
      if (a === undefined) return false;
      if (a.mod % b.residue.mod !== 0n) return false;
      if (floorMod(a.rem - b.residue.rem, b.residue.mod) !== 0n) return false;
    }
    return true;
  }

  /**
   * The membership as a result writes it: expanded, `rem` left out when it is 0.
   *
   * @example
   * ```ts
   * Membership.RAT_NE_0.data(); // { domain: "rat", ne: 0 }
   * ```
   */
  data(): MembershipData {
    const out: { -readonly [K in keyof MembershipData]: MembershipData[K] } = { domain: this.domain };
    if (this.lower !== undefined) out[this.lower.strict ? "gt" : "ge"] = this.lower.value;
    if (this.upper !== undefined) out[this.upper.strict ? "lt" : "le"] = this.upper.value;
    if (this.ne !== undefined) out.ne = this.ne.data();
    if (this.residue !== undefined) {
      out.mod = Rat.of(this.residue.mod);
      if (this.residue.rem !== 0n) out.rem = Rat.of(this.residue.rem);
    }
    return out;
  }
}

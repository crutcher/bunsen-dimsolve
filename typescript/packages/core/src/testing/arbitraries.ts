/**
 * fast-check arbitraries for the core's domain types, shared by the property tests. Test-only: the build leaves
 * this directory out.
 *
 * @module
 */
import * as fc from "fast-check";
import { Rat } from "../rational.js";

/** Any rational, from small numerators and denominators, so that laws reach equal values often. */
export const arbRat: fc.Arbitrary<Rat> = fc
  .tuple(fc.bigInt({ min: -60n, max: 60n }), fc.bigInt({ min: 1n, max: 12n }))
  .map(([n, d]) => Rat.of(n, d));

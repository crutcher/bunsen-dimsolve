#!/usr/bin/env node
/**
 * The dimsolve command line.
 *
 * @module
 */

const USAGE = "usage: dimsolve run CASE [LABEL] | dimsolve conformance DIR";

/** Runs the command line on its arguments, and gives the exit code. */
export function main(args: readonly string[]): number {
  if (args.length === 0) {
    process.stderr.write(`${USAGE}\n`);
    return 2;
  }
  process.stderr.write(`${USAGE}\n`);
  return 2;
}

process.exitCode = main(process.argv.slice(2));

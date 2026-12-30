/**
 * Writing a conformance check's report (conformance/README.md, The reference's check), as text for a reader, or as
 * YAML for an agent.
 *
 * - **Text:** the guarantees and strategies it ran under; then each finding, grouped by group or case, then by kind,
 *   with its file, its place, its profile, what the file holds and what this implementation gives; each profile
 *   skipped, with its reason; then the counts, by case, with the levels checked but not proven, and by kind.
 * - **YAML:** a list, an item a finding, `{case, test, kind, file, at: {profile, path}, expected, got}`, `test` and
 *   each part of `at` only where the finding has one, with the run's settings and the counts as comments.
 *
 * @module
 */
import { profileLabel, targetLabel } from "@caliper-contracts/core";
import { type CorpusCheck, corpusCounts, type Finding, KINDS } from "./check.js";

function guaranteesText(c: CorpusCheck): string {
  const g = Object.entries(c.guarantees)
    .filter(([, on]) => on)
    .map(([k]) => k);
  return g.length > 0 ? g.join(", ") : "none (outcomes only)";
}

function header(c: CorpusCheck): string[] {
  const only = c.kinds.length < KINDS.length ? [`only: ${c.kinds.join(", ")}`] : [];
  return [
    `profile: ${profileLabel(c.implemented)}`,
    `guarantees: ${guaranteesText(c)}`,
    `strategies: ${targetLabel(c.target)}`,
    ...only,
  ];
}

function counts(c: CorpusCheck): string[] {
  const n = corpusCounts(c);
  return [
    `${n.cases} cases: ${n.passed} passed, ${n.differ} differ, ${n.malformed} malformed; ${n.groupsMalformed} groups malformed; ${n.skipped} profiles skipped; ${n.levelsChecked} levels checked, not proven (up to ${profileLabel(c.implemented)})`,
    `differences: ${KINDS.map((k) => `${k} ${n.kinds[k]}`).join(", ")}`,
  ];
}

function findingLine(f: Finding): string {
  const at = f.profile === undefined ? "" : ` (at ${f.profile})`;
  return `${f.file}: ${f.place}${at}: expected ${f.expected}, got ${f.got}`;
}

function grouped(name: string, findings: readonly Finding[], more: readonly string[]): string[] {
  if (findings.length === 0 && more.length === 0) return [];
  const lines = [name];
  for (const k of KINDS) {
    const of = findings.filter((f) => f.kind === k);
    if (of.length === 0) continue;
    lines.push(`  ${k}`, ...of.map((f) => `    ${findingLine(f)}`));
  }
  return [...lines, ...more];
}

/**
 * Writes a check as text: its settings, each group and case with a finding or a skip, and the counts.
 *
 * @example
 * ```ts
 * formatText(check);
 * // "profile: L5-latent\nguarantees: diagnostics, pruning, stages\n…\nl2/cancelled_divisor\n  compiled\n    compiled.yaml: …"
 * ```
 */
export function formatText(c: CorpusCheck): string {
  const lines = header(c);
  for (const g of c.groups) lines.push(...grouped(`${g.group} (group)`, g.findings, []));
  for (const x of c.cases) {
    const skips = x.skipped.length === 0 ? [] : ["  skipped", ...x.skipped.map((s) => `    ${s.label}: ${s.reason}`)];
    lines.push(...grouped(x.id, x.findings, skips));
  }
  lines.push(...counts(c));
  return `${lines.join("\n")}\n`;
}

/** A string as a YAML double-quoted scalar. */
function q(s: string): string {
  return JSON.stringify(s).replace(
    /[\u0085\u2028\u2029]/g,
    (ch) => `\\u${(ch.codePointAt(0) as number).toString(16).padStart(4, "0")}`,
  );
}

function yamlItem(where: string, f: Finding): string {
  const at = [...(f.profile === undefined ? [] : [`profile: ${q(f.profile)}`]), `path: ${q(f.place)}`];
  const fields = [
    `case: ${q(where)}`,
    ...(f.test === undefined ? [] : [`test: ${q(f.test)}`]),
    `kind: ${f.kind}`,
    `file: ${q(f.file)}`,
    `at: {${at.join(", ")}}`,
    `expected: ${q(f.expected)}`,
    `got: ${q(f.got)}`,
  ];
  return `- {${fields.join(", ")}}`;
}

/**
 * Writes a check as YAML, for an agent: a list of the findings, a group's under the group's id as `case`, `.` for
 * the corpus's own folder, with the settings, each skip and the counts as comments.
 *
 * @example
 * ```ts
 * formatYaml(check);
 * // "# profile: L5-latent\n…\n- {case: \"levels/l2/rank\", kind: compiled, file: \"compiled.yaml\", at: {profile: \"L2\", path: …}, …}\n…"
 * ```
 */
export function formatYaml(c: CorpusCheck): string {
  const items = [
    ...c.groups.flatMap((g) => g.findings.map((f) => yamlItem(g.group, f))),
    ...c.cases.flatMap((x) => x.findings.map((f) => yamlItem(x.id, f))),
  ];
  const skips = c.cases.flatMap((x) => x.skipped.map((s) => `${x.id} skipped ${s.label}: ${s.reason}`));
  const comments = (ls: readonly string[]) => ls.map((l) => `# ${l}`);
  const body = items.length === 0 ? ["[]"] : items;
  return `${[...comments(header(c)), ...body, ...comments(skips), ...comments(counts(c))].join("\n")}\n`;
}

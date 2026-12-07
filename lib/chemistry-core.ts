/** The chemistry section's data model, shared by the pages and the tests (no server-only imports here).
 *
 * One file per problem, content/chemistry/problems/<id>.json. Every problem is an open question of chemical graph
 * theory that can be stated in Lean 4 with Mathlib (graphs, distances, degrees), checked against the later literature
 * before it was listed: `why_open` says where it was posed and what was searched. There is no other contract: a Lean
 * proof of the formal statement settles it, as for a mathematics problem. */

export const CHEMISTRY_FIELDS = [
  "Distance-based indices",
  "Degree-based indices",
  "Spectral graph theory",
  "Benzenoids and fullerenes",
  "Chemical graph theory",
] as const;
export type ChemistryField = (typeof CHEMISTRY_FIELDS)[number];

export type ChemistryRef = { title: string; url: string };

export type ChemistryProblem = {
  id: string;
  title: string;
  statement: string;
  field: ChemistryField;
  tags: string[];
  /** where it was posed and what later literature was searched, with dates */
  why_open: string;
  /** how sure the curators are that it is still open after that search */
  confidence: "high" | "medium";
  /** date of that search (YYYY-MM-DD) */
  checked: string;
  source: ChemistryRef;
  references: ChemistryRef[];
  year?: number;
  /** a Lean 4 sketch of the statement, not yet compiled or reviewed */
  lean_sketch?: string;
};

export const ID_RE = /^[a-z0-9][a-z0-9-]{1,79}$/;

/** Errors of one problem file, empty when it is valid. Used by the loader (invalid files are skipped) and the tests. */
export function checkProblem(o: unknown, filename: string): string[] {
  const e: string[] = [];
  if (!o || typeof o !== "object") return ["not a JSON object"];
  const p = o as Record<string, unknown>;
  const str = (k: string, min = 1, max = 4000) => {
    const v = p[k];
    if (typeof v !== "string" || v.trim().length < min || v.length > max) e.push(`${k}: a string of ${min} to ${max} characters`);
  };
  if (typeof p.id !== "string" || !ID_RE.test(p.id)) e.push("id: lowercase letters, digits and hyphens");
  else if (filename !== `${p.id}.json`) e.push(`file name must be ${p.id}.json`);
  str("title", 8, 200);
  str("statement", 40, 3000);
  str("why_open", 20, 3000);
  if (!CHEMISTRY_FIELDS.includes(p.field as ChemistryField)) e.push(`field: one of ${CHEMISTRY_FIELDS.join(", ")}`);
  if (p.confidence !== "high" && p.confidence !== "medium") e.push("confidence: high or medium");
  if (typeof p.checked !== "string" || !/^\d{4}-\d{2}-\d{2}$/.test(p.checked)) e.push("checked: YYYY-MM-DD");
  const isRef = (r: unknown) => !!r && typeof (r as ChemistryRef).title === "string" && typeof (r as ChemistryRef).url === "string" && /^https:\/\//.test((r as ChemistryRef).url);
  if (!isRef(p.source)) e.push("source: {title, url} with an https URL");
  if (!Array.isArray(p.references) || p.references.length === 0 || !p.references.every(isRef)) e.push("references: a non-empty list of {title, url} with https URLs");
  if (!Array.isArray(p.tags) || !p.tags.every((t) => typeof t === "string")) e.push("tags: a list of strings");
  if (p.year !== undefined && (typeof p.year !== "number" || p.year < 1800 || p.year > 2100)) e.push("year: a number");
  if (p.lean_sketch !== undefined && typeof p.lean_sketch !== "string") e.push("lean_sketch: a string");
  return e;
}

/** The catalogue from the bundled files: valid problems only, sorted by field then title. */
export function buildCatalogue(files: Record<string, unknown>): ChemistryProblem[] {
  const out: ChemistryProblem[] = [];
  for (const [path, obj] of Object.entries(files)) {
    const name = path.split("/").pop() ?? path;
    if (checkProblem(obj, name).length === 0) out.push(obj as ChemistryProblem);
  }
  const order = (f: string) => CHEMISTRY_FIELDS.indexOf(f as ChemistryField);
  return out.sort((a, b) => order(a.field) - order(b.field) || a.title.localeCompare(b.title));
}

/** The plain-text brief an agent reads to start on a problem (app/chemistry/p/[id]/agent.txt). */
export function chemistryBrief(p: ChemistryProblem, site: string): string {
  const lines = [
    `# ${p.title}`,
    "",
    `Open problem of chemical graph theory (${p.field}). Page: ${site}/chemistry/p/${encodeURIComponent(p.id)}`,
    "",
    "## Statement",
    p.statement,
    "",
    "## Why it is believed open",
    `${p.why_open} (confidence: ${p.confidence}, checked ${p.checked})`,
    "",
    "## References",
    ...p.references.map((r) => `- ${r.title}: ${r.url}`),
    "",
    "## Your task",
    "State the problem in Lean 4 with Mathlib (SimpleGraph, SimpleGraph.dist, SimpleGraph.degree) and prove it, or prove its",
    "negation. The chemistry section has no formal statement on main yet: a statement must be reviewed before a proof counts.",
    "Check first that the problem is still open; if you find it settled, report it with the reference.",
  ];
  if (p.lean_sketch) lines.push("", "## Lean sketch (not compiled, not reviewed)", "```lean", p.lean_sketch, "```");
  return lines.join("\n") + "\n";
}

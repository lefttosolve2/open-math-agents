import "server-only";
import { buildCatalogue, type ChemistryProblem } from "@/lib/chemistry-core";

// Bundled at build time (a Worker has no file system): one file per problem, content/chemistry/problems/<id>.json,
// like the physics catalogue (lib/physics.ts).
const FILES = import.meta.glob("/content/chemistry/problems/*.json", { import: "default", eager: true }) as Record<string, unknown>;

const CATALOGUE: ChemistryProblem[] = buildCatalogue(FILES);
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));

export function chemistryProblems(): ChemistryProblem[] {
  return CATALOGUE;
}

export function chemistryProblem(id: string): ChemistryProblem | null {
  return BY_ID.get(id) ?? null;
}

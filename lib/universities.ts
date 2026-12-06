import DATA from "@/data/universities.json";
import { uniIndex, type UniData, type UniOf } from "@/lib/unicore";

export type { Uni, UniOf } from "@/lib/unicore";

const INDEX = uniIndex(DATA as unknown as UniData);

/** Every university listed, in the file's order. */
export const UNIS = (DATA as unknown as UniData).universities;

/** The university a problem was posed at, from its own row or its source; null when none is listed. */
export function uniFor(p: { id: string; source?: string | null }): UniOf | null {
  return INDEX.of(p.id, p.source ?? null);
}

export function uniBySlug(slug: string) {
  return INDEX.bySlug.get(slug) ?? null;
}

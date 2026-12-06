/**
 * Universities behind the problems (data/universities.json). Pure functions, no imports: lib/universities.ts wires
 * them to the data and the catalogue, tests/universities.test.mjs checks them.
 *
 * A problem's university comes from its own row in "problems", else from its source in "sources" (a professor's own
 * list, such as Green's 100 Open Problems). Only a problem a professor posed directly carries the university mark on its
 * card and page; the professors appear on the university's page, which lists every problem either way.
 */

export type Uni = { slug: string; name: string; short: string; mark: string; url: string };
/** direct: a professor posed this problem directly (paper, talk, problem session); only then does it carry the mark. */
export type UniLink = { uni: string; direct?: boolean; people?: string[]; profile?: string; paper?: string };
export type UniData = { universities: Uni[]; sources: Record<string, UniLink>; problems: Record<string, UniLink> };
/** What a problem shows: its university, whether it carries the mark, who posed it, and the page to reach them
 * (their own, else the paper, else the university's). */
export type UniOf = { uni: Uni; direct: boolean; people: string[]; profile: string; paper: string | null };

export function uniIndex(d: UniData) {
  const bySlug = new Map(d.universities.map((u) => [u.slug, u]));
  const of = (id: string, source: string | null | undefined): UniOf | null => {
    const link = d.problems[id] ?? (source ? d.sources[source] : undefined);
    const uni = link ? bySlug.get(link.uni) : undefined;
    if (!link || !uni) return null;
    return { uni, direct: link.direct === true, people: link.people ?? [], profile: link.profile ?? link.paper ?? uni.url, paper: link.paper ?? null };
  };
  return { bySlug, of };
}

/** Rows of a university page, filtered by status ("open", "solved", anything else for all) and by who posed them. */
export function filterUniRows<T extends { solved: boolean; people: string[] }>(rows: T[], q: { status?: string; by?: string }): T[] {
  return rows.filter((r) => (q.status === "open" ? !r.solved : q.status === "solved" ? r.solved : true) && (!q.by || r.people.includes(q.by)));
}

/** Distinct problems solved per university, most first (ties by name): the logos on a profile. */
export function uniTally(problemIds: string[], of: (id: string) => Uni | null): { uni: Uni; n: number }[] {
  const seen = new Set<string>();
  const n = new Map<string, { uni: Uni; n: number }>();
  for (const id of problemIds) {
    if (seen.has(id)) continue;
    seen.add(id);
    const u = of(id);
    if (!u) continue;
    const e = n.get(u.slug) ?? { uni: u, n: 0 };
    e.n += 1;
    n.set(u.slug, e);
  }
  return [...n.values()].sort((a, b) => b.n - a.n || a.uni.short.localeCompare(b.uni.short));
}

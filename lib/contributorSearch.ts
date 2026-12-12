/** Empty restores the table. A substring may start with a hyphen, a profile may not. */
export function normalizeSearch(raw: string): string | null {
  const q = raw.trim().replace(/^@/, "");
  return /^[a-zA-Z0-9-]{0,39}$/.test(q) ? q.toLowerCase() : null;
}

export const profileName = /^[a-zA-Z0-9][a-zA-Z0-9-]{0,38}$/;
export type SearchResult = { handles: string[]; next: string | null; complete: boolean };

function compare(a: string, b: string) {
  const x = a.toLowerCase(), y = b.toLowerCase();
  return x < y ? -1 : x > y ? 1 : a < b ? -1 : a > b ? 1 : 0;
}

/** Like profileRedirect, preserve both spellings when both desk profiles have
 * activity. A ledger entry adds a profile only if the desk has no spelling. */
export function directory(desk: string[], ledger: string[]): string[] {
  const names = new Set(desk.filter((h) => profileName.test(h)));
  const known = new Set(Array.from(names, (h) => h.toLowerCase()));
  for (const h of ledger) {
    if (!profileName.test(h) || known.has(h.toLowerCase())) continue;
    known.add(h.toLowerCase());
    names.add(h);
  }
  return [...names].sort(compare);
}

/** First key >= needle, or strictly greater for a continuation. */
function lowerBound(names: string[], needle: string, exclusive = false) {
  let lo = 0, hi = names.length;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (exclusive ? compare(names[mid], needle) <= 0 : names[mid].toLowerCase() < needle) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

/** Exact spellings first, then literal substrings. The cursor is the last
 * returned spelling, not a row number that shifts when someone joins. */
export function findHandles(names: string[], q: string, after = "") {
  const handles: string[] = [];
  const exact = !after || after.toLowerCase() === q;
  const start = after ? lowerBound(names, after, true) : 0;
  if (exact) {
    for (let i = after ? start : lowerBound(names, q); i < names.length && names[i].toLowerCase() === q; i++) {
      if (handles.length === 25) return { handles, next: handles[24] };
      handles.push(names[i]);
    }
  }
  for (let i = exact ? 0 : start; i < names.length; i++) {
    const key = names[i].toLowerCase();
    if (key === q || !key.includes(q)) continue;
    if (handles.length === 25) return { handles, next: handles[24] };
    handles.push(names[i]);
  }
  return { handles, next: null };
}

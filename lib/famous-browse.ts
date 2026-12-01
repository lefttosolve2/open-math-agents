/** Static catalogue order: fame, then difficulty, then ID (same order as text results sorted by fame). */
type RankedCard = { id: string; kind: string; source: string; fields: readonly string[]; fame: number; difficulty: number };
type BrowseOptions = {
  kind?: string; source?: string; field?: string; limit?: number; offset?: number;
  hideSolved?: boolean; solved?: ReadonlySet<string>;
};
const KINDS = new Set(["all", "open", "known", "warmup", "unformalized"]);

export function famousFirst(a: RankedCard, b: RankedCard) {
  return b.fame - a.fame || b.difficulty - a.difficulty || a.id.localeCompare(b.id);
}

export function pageOf<T>(items: readonly T[], options: BrowseOptions) {
  const offset = Math.max(0, options.offset ?? 0);
  const limit = Math.min(200, Math.max(1, options.limit ?? 30));
  return { total: items.length, items: items.slice(offset, offset + limit) };
}

/**
 * Cache only static order, never a query or solved status. Build each known kind lazily so
 * a first visit to the homepage sorts only its open problems, not the entire catalogue.
 * The arrays are private and contain references to existing cards, not copies of cards.
 */
export function createFamousBrowse<T extends RankedCard>(cards: readonly T[]) {
  const orders = new Map<string, readonly T[]>();
  return (query: BrowseOptions) => {
    const { source, field, solved } = query;
    const kind = query.kind || "all";
    if (!KINDS.has(kind)) return pageOf<T>([], query);
    let ordered = orders.get(kind);
    if (!ordered) {
      ordered = (kind === "all" ? cards.slice() : cards.filter((p) => p.kind === kind)).sort(famousFirst);
      orders.set(kind, ordered);
    }
    const bySource = source && source !== "all" ? source : undefined;
    const byField = field && field !== "all" ? field : undefined;
    const exclusions = query.hideSolved ? solved : undefined;
    const matched = bySource || byField || exclusions ? ordered.filter((p) =>
      (!bySource || p.source === bySource) && (!byField || p.fields.includes(byField)) && !exclusions?.has(p.id)
    ) : ordered;
    return pageOf(matched, query);
  };
}

/** Overflow pages are immutable. The legacy root is replaced only after every page is stored. */
export type PendingKv = {
  order?: ReturnType<typeof import("./pending-order").publicationOrder>;
  get(key: string, options: { type: "json"; cacheTtl?: number }): Promise<unknown>;
  put(key: string, value: string, options: { expirationTtl: number }): Promise<void>;
};

type Feed = "items" | "prs" | "others" | "extra";
type Overflow = { generation: string; count: number };
type Desk = { at: string; batchesAt?: string; items: unknown[]; overflow?: Overflow };
type Snapshot<T, F extends Feed> = { statusCount?: number; publication?: string; desk?: Desk; at: string; overflow?: Overflow; extra?: T[]; extraOverflow?: Overflow; extraUnavailable?: boolean } & Record<F, T[]>;
const ROOT_ROWS = 20_000;
const PAGE_ROWS = 4_000;
const ROOT_TTL = 7_200;

// Check the relationship between the two feeds before either is written.
// The status feed has one row per PR. A batch has one desk row per file,
// whereas older publishers sent only titles (including non-problem titles).
export function validPendingPacket(items: unknown[], prs: unknown, states: ReadonlySet<string>): boolean {
  type Row = { pr: number; id: string; since: string; st?: unknown; f?: unknown };
  function valid(x: unknown): x is Row {
    if (!x || typeof x !== "object") return false;
    const r = x as Row;
    return Number.isSafeInteger(r.pr) && r.pr > 0 && typeof r.id === "string" &&
      typeof r.since === "string" && r.since.length <= 25 && Number.isFinite(Date.parse(r.since));
  }
  // The PR feed uses jq's title parser. The desk also strips "Physics result"
  // and Python's whitespace set includes U+001C–001F and U+0085.
  function deskId(title: string) {
    return title.replace(/[\u001c-\u001f\u0085]/g, " ")
      .replace(/^(?:proof|disproof|statement|reduction|reduce|step|formalize|Proof|Physics result)\s*:\s*/, "").trim();
  }
  const members = new Map<number, Row>();
  if (prs !== undefined) {
    if (!Array.isArray(prs)) return false;
    for (const row of prs) {
      if (!valid(row) || members.has(row.pr) ||
          (row.st !== undefined && (typeof row.st !== "string" || !states.has(row.st)))) return false;
      members.set(row.pr, row);
    }
  }
  const seen = new Map<number, Set<string> | null>();
  for (const item of items) {
    if (!valid(item)) return false;
    const { pr, id, since, f } = item;
    const row = members.get(pr);
    if (prs !== undefined && (!row || row.st === "rejected" || since !== row.since)) return false;
    if (f === undefined) {
      if (seen.has(pr) || (row && row.id !== id && deskId(row.id) !== id)) return false;
      seen.set(pr, null);
    } else {
      if (typeof f !== "string" || /^(?:proofs|reductions|statements)\/([A-Za-z0-9_.'-]{1,200})\.lean$/.exec(f)?.[1] !== id ||
          (row && !/^[\s\u001c-\u001f\u0085]*\[batch\]/i.test(row.id))) return false;
      const paths = seen.get(pr);
      if (paths === null || paths?.has(f)) return false;
      if (paths) paths.add(f);
      else seen.set(pr, new Set([f]));
    }
  }
  return true;
}

/**
 * Commit both required feeds in one status root. The desk prefix travels
 * inside this root, with any remaining files staged under immutable keys.
 * The old desk key is a compatibility copy for readers predating the pair.
 */
export async function writePublication(
  kv: PendingKv, statusKey: string, deskKey: string, desk: Desk,
  metadata: { at: string; [k: string]: unknown }, prs: unknown[], ticket?: string,
) {
  if (!!kv.order !== !!ticket) throw new Error("Pending publication mode mismatch");
  if (desk.at !== metadata.at) throw new Error("Different publication times");
  const publication = crypto.randomUUID();
  const part: Desk = { ...desk, items: desk.items.slice(0, PAGE_ROWS) };
  if (desk.items.length > PAGE_ROWS) {
    part.overflow = await writePages(kv, deskKey, desk.items, PAGE_ROWS, publication);
  }
  await writeSnapshot(kv, statusKey, "prs", {
    ...metadata, publication, statusCount: prs.length, desk: { ...part, key: deskKey, count: desk.items.length },
  }, prs);
  if (kv.order) {
    // All pages and the root are immutable. Publish only by changing the
    // authoritative pointer. No delayed mirror write can affect this mode.
    if (!await kv.order.commit(ticket!, publication, metadata.at)) throw new SupersededPublication();
    return { publication, ordered: true };
  }
  // A legacy copy can lag. It must never determine the success of the
  // authoritative commit, nor be paired with a versioned status snapshot.
  let mirrored = true;
  try {
    if (part.overflow) {
      const prior = await kv.get(deskKey, { type: "json", cacheTtl: 60 });
      if (prior) await kv.put(`${deskKey}:${part.overflow.generation}:previous`, JSON.stringify(prior), { expirationTtl: ROOT_TTL });
    }
    await kv.put(deskKey, JSON.stringify({ ...part, publication }), { expirationTtl: ROOT_TTL });
  } catch { mirrored = false; }
  return { publication, mirrored };
}

export class SupersededPublication extends Error {}

function rootKey(key: string, id: string) {
  return `${key}:${id}:root`;
}

export async function writeSnapshot<T>(
  kv: PendingKv, key: string, field: Feed, metadata: { at: string; queue?: unknown; [k: string]: unknown }, rows: T[],
) {
  // Keep the profile-only supplement out of the filing-order population.
  // Its pages, like the main pages, are immutable and addressed by this root.
  if (field === "prs" && Array.isArray(metadata.extra) && metadata.extra.length > PAGE_ROWS) {
    const extra = metadata.extra;
    try {
      const extraOverflow = await writePages(kv, key, extra, PAGE_ROWS);
      metadata = { ...metadata, extra: extra.slice(0, PAGE_ROWS), extraOverflow };
    } catch {
      // Preserve publication of the shared records. A partial supplement
      // must not masquerade as an empty one during profile or recovery reads.
      metadata = { ...metadata, extra: undefined, extraUnavailable: true };
    }
  }
  // Existing readers expect the first 20,000 entries in the root. KV accepts
  // 25 MiB per value. Long, escaped rejection reasons can exceed it even below 20,000.
  let first = rows.length <= ROOT_ROWS ? rows : rows.slice(0, ROOT_ROWS);
  let root = JSON.stringify({ ...metadata, [field]: first });
  if (root.length > 7 * 1024 * 1024 && new TextEncoder().encode(root).length > 24 * 1024 * 1024) {
    first = rows.slice(0, PAGE_ROWS);
    root = JSON.stringify({ ...metadata, [field]: first });
  }
  const id = typeof metadata.publication === "string" ? metadata.publication : undefined;
  const overflow = rows.length > first.length ? await writePages(kv, key, rows, first.length, id) : undefined;
  const generation = overflow?.generation ?? (field === "prs" ? id : undefined);
  if (generation && !kv.order) {
    // Even a small status list may depend on several required desk pages.
    const previous = await kv.get(key, { type: "json", cacheTtl: 60 });
    // Refuse an overtaken request when a newer commit is already visible.
    // KV has no compare-and-swap. Writers still need external serialization.
    if (id && previous && Date.parse((previous as { at: string }).at) > Date.parse(metadata.at)) {
      throw new SupersededPublication("Superseded pending publication");
    }
    if (previous) await kv.put(`${key}:${generation}:previous`, JSON.stringify(previous), { expirationTtl: ROOT_TTL });
  }
  if (overflow) root = JSON.stringify({ ...metadata, [field]: first, overflow });
  if (kv.order && !id) throw new Error("Missing publication ID");
  await kv.put(kv.order ? rootKey(key, id!) : key, root, { expirationTtl: ROOT_TTL });
}

async function writePages<T>(kv: PendingKv, key: string, rows: T[], prefix: number, generation: string = crypto.randomUUID()) {
  for (let offset = prefix; offset < rows.length; offset += PAGE_ROWS) {
    const page = (offset - prefix) / PAGE_ROWS;
    const values = rows.slice(offset, offset + PAGE_ROWS);
    await kv.put(`${key}:${generation}:${page}`, JSON.stringify(values), { expirationTtl: ROOT_TTL + 3600 });
  }
  return { generation, count: rows.length - prefix };
}

async function* extras<T>(kv: PendingKv, key: string, root: { at: string; extra?: T[]; extraOverflow?: Overflow }) {
  if (root.extra == null && !root.extraOverflow) return;
  if (!Array.isArray(root.extra)) throw new Error("Missing profile supplement");
  yield root.extra;
  yield* overflowPages<T, "extra">(kv, key, "extra", { at: root.at, extra: root.extra, overflow: root.extraOverflow }, 1);
}

async function orderedRoot<S extends { publication?: string; at: string }>(kv: PendingKv, key: string, id: string): Promise<S> {
  const root = await kv.get(rootKey(key, id), { type: "json", cacheTtl: 60 }) as S | null;
  const age = root && Date.now() - Date.parse(root.at);
  if (!root || root.publication !== id || age === null || !(age >= 0 && age < ROOT_TTL * 1000)) {
    throw new Error("Unavailable pending publication");
  }
  return root;
}

export async function readSnapshot<T, F extends Feed, S extends Snapshot<T, F>>(
  kv: PendingKv, key: string, field: F, mode: "paired" | "display" = "paired",
): Promise<S | null> {
  if (kv.order) {
    // Ordered readers never consult mutable legacy roots. The preceding
    // pointer was captured in the same commit, even if the new root is late.
    if (field === "items") return null;
    const { current_id, previous_id } = await kv.order.head();
    if (!current_id) return null;
    try {
      return await loadPages(kv, key, field, await orderedRoot<S>(kv, key, current_id), mode);
    } catch (error) {
      if (!previous_id || field !== "prs") throw error;
      return loadPages(kv, key, field, await orderedRoot<S>(kv, key, previous_id), mode);
    }
  }
  const root = await kv.get(key, { type: "json", cacheTtl: 60 }) as S | null;
  if (!root) return null;
  try {
    return await loadPages(kv, key, field, root, mode);
  } catch (error) {
    const generation = root.publication ?? root.overflow?.generation;
    if (!generation || !/^[0-9a-f-]{36}$/.test(generation)) throw error;
    const previous = await kv.get(`${key}:${generation}:previous`, { type: "json", cacheTtl: 60 }) as S | null;
    // Never use an independently written legacy desk as rollback for a pair.
    if (!previous || (root.publication && !previous.publication) ||
        !(Date.parse(previous.at) <= Date.now() && Date.now() - Date.parse(previous.at) < ROOT_TTL * 1000)) throw error;
    return loadPages(kv, key, field, previous, mode);
  }
}

function validateRows<T, F extends Feed>(root: Snapshot<T, F>, field: F) {
  if (!Array.isArray(root[field])) throw new Error("Missing pending rows");
  if (field === "prs" && root.publication &&
      (root.statusCount !== root[field].length + (root.overflow?.count ?? 0) ||
       (root.overflow && root.overflow.generation !== root.publication))) {
    throw new Error("Invalid status manifest");
  }
}

async function loadPages<T, F extends Feed, S extends Snapshot<T, F>>(kv: PendingKv, key: string, field: F, root: S, mode: "paired" | "display"): Promise<S> {
  validateRows(root, field);
  if (field === "prs" && (root.publication !== undefined || root.desk !== undefined)) {
    const desk = root.desk as Desk & { key: string; count: number };
    if (!root.publication || !/^[0-9a-f-]{36}$/.test(root.publication) || !desk ||
        (desk.overflow && desk.overflow.generation !== root.publication) ||
        desk.at !== root.at || !Array.isArray(desk.items) || typeof desk.key !== "string" ||
        !Number.isSafeInteger(desk.count) || desk.count !== desk.items.length + (desk.overflow?.count ?? 0)) {
      throw new Error("Invalid pending pair");
    }
    // A profile never needs the desk. Discard its prefix so the display
    // cache cannot be mistaken for a complete assignment snapshot.
    if (mode === "display") delete root.desk;
    else for await (const page of overflowPages<unknown, "items">(kv, desk.key, "items", desk, 4)) desk.items.push(...page);
  }
  for await (const values of overflowPages<T, F>(kv, key, field, root, 4)) root[field].push(...values);
  if (field === "prs" && (root.extra !== undefined || root.extraOverflow)) {
    try {
      const rows: T[] = [];
      for await (const page of extras<T>(kv, key, root)) rows.push(...page);
      root.extra = rows;
    } catch {
      // A late optional page cannot invalidate the shared filing-order list.
      delete root.extra;
      root.extraUnavailable = true;
    }
  }
  return root;
}

/** Walk one complete published generation without retaining its overflow pages in memory. */
export async function* snapshotPages<T, F extends Feed>(kv: PendingKv, key: string, field: F): AsyncGenerator<T[]> {
  const pointer = await kv.order?.head();
  // An uninitialized handover cannot certify a complete, empty journal.
  if (pointer && !pointer.current_id) throw new Error("No ordered publication to recover");
  const root = pointer?.current_id
    ? await orderedRoot<Snapshot<T, F>>(kv, key, pointer.current_id)
    : await kv.get(key, { type: "json", cacheTtl: 60 }) as Snapshot<T, F> | null;
  if (!root) return;
  validateRows(root, field);
  if (root.extraUnavailable) throw new Error("Missing profile supplement");
  yield root[field];
  yield* overflowPages<T, F>(kv, key, field, root, 1);
  if (field === "prs") yield* extras<T>(kv, key, root);
}

async function* overflowPages<T, F extends Feed>(
  kv: PendingKv, key: string, field: F, root: Snapshot<T, F>, batchSize: number,
): AsyncGenerator<T[]> {
  if (!root.overflow) return;
  const { count, generation } = root.overflow;
  if (![ROOT_ROWS, PAGE_ROWS].includes(root[field].length) || !Number.isSafeInteger(count) || count <= 0 ||
      typeof generation !== "string" || !/^[0-9a-f-]{36}$/.test(generation)) throw new Error("Invalid pending manifest");
  // Keep each request on one generation, even if a new publish finishes during the read.
  // A missing page is a failed read; never report the prefix as a complete snapshot.
  const pageCount = Math.ceil(count / PAGE_ROWS);
  for (let firstPage = 0; firstPage < pageCount; firstPage += batchSize) {
    const pages = await Promise.all(Array.from({ length: Math.min(batchSize, pageCount - firstPage) }, (_, i) =>
      kv.get(`${key}:${generation}:${firstPage + i}`, { type: "json", cacheTtl: 60 })));
    for (const [i, values] of pages.entries()) {
      const expected = Math.min(PAGE_ROWS, count - (firstPage + i) * PAGE_ROWS);
      if (!Array.isArray(values) || values.length !== expected) throw new Error("Missing pending page");
      yield values;
    }
  }
}

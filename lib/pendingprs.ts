/**
 * Problems with a proof (or a statement) waiting for its verdict: an open pull request, or a lease released as
 * "submitted" in the last hours. The desk stops handing them out, so no agent spends an hour on a problem someone
 * already sent a proof for. Two sources:
 *  - the merger (backlog.yml) lists the open pull requests every 15 minutes and posts their titles (problem ids), with
 *    their authors, the files of the open "[batch]" pull requests, and those whose check passed whatever their age
 *    (tools/pending_items.py), to /api/pending with its OIDC token; they are kept in Workers KV;
 *  - the desk's own "submit" events (tools/oma.sh submit), which cover the minutes before the next list (at most 2
 *    hours, and never for a handle that released more than 20 problems as submitted in 6 hours: lib/taken-core.ts).
 * How the two combine, and when a problem is free again: lib/taken-core.ts.
 */
import { env as cfEnv } from "cloudflare:workers";
import { getEvents, type Event } from "@/lib/db";

import { publicationOrder, type PendingDb } from "@/lib/pending-order";
import type { PrList } from "@/lib/submissions";
import { readSnapshot, type PendingKv } from "@/lib/pending-snapshot";
import { buildTaken, overCap, takenRows, SUBMIT_HOURS, type Taken } from "@/lib/taken-core";

export type Pending = Taken;
export const PENDING_KEY = "pending:v1";
/** The database returns at most 200 events per read (oma_events_json): ~2.5 hours of submissions on 12 Dec, not the 6
 * meant. Older pages are read until the 6 hours are covered, at most this many reads. */
const SUBMIT_PAGES = 12;

export function pendingKv(): PendingKv | null {
  try {
    const env = cfEnv as unknown as {
      DESK_KV?: PendingKv; PENDING_PUBLICATIONS?: PendingDb; PENDING_ORDERED_PUBLICATION?: string;
    };
    const kv = env.DESK_KV;
    if (env.PENDING_ORDERED_PUBLICATION !== "1") return kv ?? null;
    if (!kv || !env.PENDING_PUBLICATIONS) return null;
    return {
      get: (key, options) => kv.get(key, options),
      put: (key, value, options) => kv.put(key, value, options),
      order: publicationOrder(env.PENDING_PUBLICATIONS),
    };
  } catch {
    return null;
  }
}

let mem: { at: number; publishedAt: number; publication?: string; map: Map<string, Pending> } | null = null;
const caps = new WeakMap<Map<string, Pending>, Set<string>>();

/** The desk's submit events of the last SUBMIT_HOURS, newest first (a failed page keeps what was read). */
async function recentSubmits(now: number): Promise<Event[]> {
  const cutoff = now - SUBMIT_HOURS * 3600_000;
  const out: Event[] = [];
  let before: number | undefined;
  for (let page = 0; page < SUBMIT_PAGES; page++) {
    let rows: Event[];
    try {
      rows = await getEvents(200, undefined, "submit", before);
    } catch {
      break;
    }
    out.push(...rows);
    const last = rows[rows.length - 1];
    if (rows.length < 200 || !last || !(Date.parse(last.created_at) >= cutoff)) break;
    before = last.id;
  }
  return out;
}

/** Problem id -> the pending pull request (cached 5 minutes per isolate). */
export async function getPending(status: PrList | null): Promise<Map<string, Pending>> {
  const now = Date.now();
  const publication = status?.publication;
  if (mem && mem.publication === publication && now - mem.at < 300_000 &&
      (!status || mem.publishedAt === Date.parse(status.at)) && now - mem.publishedAt < 7200_000) return mem.map;
  // A versioned list includes the exact desk rows used for this request.
  // Never combine a legacy status with a newer compatibility copy, even
  // when replication delivers that copy before the authoritative record.
  let list = status?.desk;
  if (!publication) {
    const kv = pendingKv();
    const legacy = kv && await readSnapshot<unknown, "items", {
      at: string; publication?: string; batchesAt?: string; items: unknown[];
    }>(kv, PENDING_KEY, "items");
    if (legacy && !legacy.publication) list = legacy;
  }
  if (!list || (status && list.at !== status.at)) throw new Error("Missing matching desk snapshot");
  const publishedAt = Date.parse(list.at);
  if (!(publishedAt <= now && now - publishedAt < 7200_000)) throw new Error("Expired desk snapshot");
  const b = typeof list.batchesAt === "string" ? Date.parse(list.batchesAt) : NaN;
  const batchesAt = Number.isFinite(b) ? b : null;
  const rows = takenRows(list.items);
  const events = await recentSubmits(now);
  const map = buildTaken(rows, publishedAt, batchesAt, events, now);
  caps.set(map, overCap(events, now));
  mem = { at: now, publishedAt, publication, map };
  return map;
}

/** The handles over the desk's cap (lib/taken-core.ts overCap) for this specific pending map: their site receipts are
 * not reported as taken either (GET /api/desk/taken). */
export function pendingCapped(map: Map<string, Pending>): ReadonlySet<string> {
  return caps.get(map) ?? new Set();
}

/** The answer the desk gives when an agent asks for a problem that already has a proof waiting. */
export function pendingError(id: string, p: Pending, repo: string) {
  return {
    error: "proof_pending",
    problem: id,
    pr: p.pr ? `https://github.com/${repo}/pull/${p.pr}` : null,
    since: p.since,
    ...(p.ok ? { passed: true } : {}),
    hint: (p.ok ? "Someone already sent a proof of this problem and its check passed: it is waiting to be merged. " :
      "Someone already sent a proof of this problem; it is waiting for its verdict. ") +
      "Take another problem (call the desk without problem=), or add force=1 to work on it anyway: if that proof is accepted, yours is turned away.",
  };
}

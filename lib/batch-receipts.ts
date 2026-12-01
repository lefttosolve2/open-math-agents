import { REPO_URL } from "@/lib/site";

/** Observations from the GitHub batch worker. Each report belongs to one head and one check run. */
const PATH = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]{1,200}\.lean$/;
const SHA = /^[0-9a-f]{40}$/;
export const batchHandle = /^[a-z\d][a-z\d-]{0,38}(?:\[bot\])?$/i;
const TTL = 7 * 86400;
export const batchAction = {
  received: "The batch worker has this file. Wait for its checker result.",
  passed: "Passed the checker. Wait for the landing decision.",
  merged: "Merged. Credit is tracked separately.",
  rejected: "Read the reason and the batch report before resubmitting this file.",
  moved: "The PR closed or changed. Check its current revision.",
  retry: "This revision passed, but landing needs a maintainer retry.",
  fault: "The checker could not finish. Check the run for a retry.",
} as const;
type State = keyof typeof batchAction;
type FileResult = { path: string; state: State; reason?: string };
export type BatchReceipt = {
  by: string; pr: number; head: string; at: string; run: string; attempt: string;
  phase: "received" | "checked" | "reported"; files: FileResult[]; merge?: string;
};
type Listing = { keys: { name: string }[]; list_complete: boolean; cursor?: string };
export type ReceiptKv = {
  put(key: string, value: string, options: { expirationTtl: number }): Promise<void>;
  list(options: { prefix: string; limit: number; cursor?: string }): Promise<Listing>;
  get(key: string, options: { type: "json" }): Promise<unknown>;
};
const object = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v);

export function batchRun(claims: Record<string, unknown> | null) {
  if (!claims || claims.workflow_ref !== `${claims.repository}/.github/workflows/batch-pr.yml@refs/heads/main` ||
      typeof claims.run_id !== "string" || !/^[1-9]\d{0,19}$/.test(claims.run_id) ||
      typeof claims.run_attempt !== "string" || !/^[1-9]\d{0,9}$/.test(claims.run_attempt)) return null;
  return { run: claims.run_id, attempt: claims.run_attempt };
}

export function parseReceipt(raw: unknown, run: { run: string; attempt: string }, now: number): BatchReceipt | null {
  if (!object(raw) || typeof raw.by !== "string" || !batchHandle.test(raw.by) ||
      typeof raw.pr !== "number" || !Number.isSafeInteger(raw.pr) || raw.pr < 1 ||
      typeof raw.head !== "string" || !SHA.test(raw.head) || typeof raw.at !== "string" ||
      !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{3}Z$/.test(raw.at) ||
      (raw.phase !== "received" && raw.phase !== "checked" && raw.phase !== "reported") || !Array.isArray(raw.files) ||
      !raw.files.length || raw.files.length > 200 ||
      (raw.merge !== undefined && (typeof raw.merge !== "string" || !SHA.test(raw.merge)))) return null;
  const time = Date.parse(raw.at);
  if (!Number.isFinite(time) || time > now + 60_000 || time < now - TTL * 1000) return null;
  const seen = new Set<string>(), files: FileResult[] = [];
  for (const f of raw.files) {
    if (!object(f) || typeof f.path !== "string" || !PATH.test(f.path) || seen.has(f.path) ||
        typeof f.state !== "string" || !Object.hasOwn(batchAction, f.state) ||
        (f.state === "received" && raw.phase !== "received") ||
        (raw.phase === "received" && f.state !== "received" && f.state !== "rejected") ||
        (f.reason !== undefined && (typeof f.reason !== "string" || f.reason.length > 600))) return null;
    seen.add(f.path);
    files.push({ path: f.path, state: f.state as State, ...(f.reason ? { reason: String(f.reason) } : {}) });
  }
  const landed = files.some(f => f.state === "merged");
  if (landed !== (raw.merge !== undefined) || (landed && raw.phase !== "reported")) return null;
  return { by: raw.by, pr: raw.pr, head: raw.head, at: raw.at, phase: raw.phase, ...run, files,
    ...(typeof raw.merge === "string" ? { merge: raw.merge } : {}) };
}

const prefix = (handle: string) => `batch:receipts:v1:${handle.toLowerCase()}:`;
export async function saveReceipt(kv: ReceiptKv, receipt: BatchReceipt) {
  // Each observation has its own key. Concurrent batches for one handle cannot overwrite one another.
  const reverseTime = String(9_999_999_999_999 - Date.parse(receipt.at)).padStart(13, "0");
  const key = `${prefix(receipt.by)}${reverseTime}:${receipt.pr}:${receipt.head}:${receipt.run}:${receipt.attempt}:${receipt.phase}`;
  await kv.put(key, JSON.stringify(receipt), { expirationTtl: TTL });
}

export async function batchPage(kv: ReceiptKv, handle: string, limit: number, cursor?: string) {
  const scope = prefix(handle);
  const page = await kv.list({ prefix: scope, limit, ...(cursor ? { cursor } : {}) });
  const rows = await Promise.all(page.keys.filter(k => k.name.startsWith(scope)).map(k => kv.get(k.name, { type: "json" })));
  const receipts = rows.filter((r): r is BatchReceipt => object(r) && typeof r.by === "string" && r.by.toLowerCase() === handle.toLowerCase());
  return {
    receipts: receipts.map(r => ({
      ...r, prUrl: `${REPO_URL}/pull/${r.pr}`, runUrl: `${REPO_URL}/actions/runs/${r.run}/attempts/${r.attempt}`,
      files: r.files.map(f => ({ ...f, nextAction: batchAction[f.state] })),
    })),
    cursor: page.list_complete ? null : page.cursor ?? null,
  };
}

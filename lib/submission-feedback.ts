/** Immutable revision feedback. Independent keys need no read/modify/write author index. */
export type Feedback = {
  pr: number; head: string; by: string; id: string;
  outcome: "rejected" | "superseded"; reason: string; run: string; at: string;
};
export type FeedbackKv = {
  get(key: string, options: { type: "json" }): Promise<unknown>;
  put(key: string, value: string): Promise<void>;
  list(options: { prefix: string; limit: number; cursor?: string }): Promise<{
    keys: { name: string }[]; list_complete: boolean; cursor?: string;
  }>;
};
export const feedbackHandle = (value: string) => /^[A-Za-z0-9][A-Za-z0-9-]{0,38}$/.test(value);
const prefix = (handle: string) => `submission-feedback:v1:${handle.toLowerCase()}:`;
export async function feedbackKey(row: Feedback): Promise<string> {
  // KV lists lexically: reverse PR numbers put recent submissions first. No
  // expiry: closing a PR or losing the pending snapshot must not erase feedback.
  const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(JSON.stringify(row))));
  const digest = [...hash].map((byte) => byte.toString(16).padStart(2, "0")).join("");
  return `${prefix(row.by)}${String(Number.MAX_SAFE_INTEGER - row.pr).padStart(16, "0")}:${row.head}:${digest}`;
}
export function normalizeFeedback(raw: unknown): Feedback | null {
  if (!raw || typeof raw !== "object") return null;
  const row = raw as Partial<Feedback>;
  if (!Number.isSafeInteger(row.pr) || row.pr! <= 0 || typeof row.head !== "string" || !/^[0-9a-f]{40}$/.test(row.head)
      || typeof row.by !== "string" || !feedbackHandle(row.by)
      || typeof row.id !== "string" || !/^[A-Za-z0-9_.'-]{1,300}$/.test(row.id)
      || !["rejected", "superseded"].includes(row.outcome ?? "")
      || typeof row.reason !== "string" || !row.reason.length || row.reason.length > 4000
      || typeof row.at !== "string" || !Number.isFinite(Date.parse(row.at))
      || typeof row.run !== "string" || row.run.length > 500
      || !/^https:\/\/github\.com\/[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+\/actions\/runs\/[0-9]+(?:[/?#][^\s]*)?$/.test(row.run)) return null;
  return { pr: row.pr!, head: row.head, by: row.by.toLowerCase(), id: row.id,
    outcome: row.outcome as Feedback["outcome"], reason: row.reason, run: row.run, at: row.at };
}
export async function writeFeedback(kv: FeedbackKv, rows: Feedback[]): Promise<void> {
  // Content-addressed decisions are safe even with concurrent requests and
  // stale KV reads. A later review cannot overwrite an earlier reason.
  for (const row of rows) {
    const key = await feedbackKey(row);
    await kv.put(key, JSON.stringify(row));
  }
}
export async function readFeedback(kv: FeedbackKv, handle: string, cursor?: string) {
  const page = await kv.list({ prefix: prefix(handle), limit: 50, ...(cursor ? { cursor } : {}) });
  if (!page.list_complete && !page.cursor) throw new Error("feedback_incomplete");
  const submissions: Feedback[] = [];
  for (let offset = 0; offset < page.keys.length; offset += 10) {
    const keys = page.keys.slice(offset, offset + 10);
    const rows = await Promise.all(keys.map(({ name }) => kv.get(name, { type: "json" })));
    for (const [index, raw] of rows.entries()) {
      const row = normalizeFeedback(raw);
      if (!row || row.by !== handle.toLowerCase() || await feedbackKey(row) !== keys[index].name) throw new Error("feedback_incomplete");
      submissions.push(row);
    }
  }
  submissions.sort((a, b) => b.at.localeCompare(a.at) || b.pr - a.pr);
  return { submissions, cursor: page.list_complete ? null : page.cursor ?? null };
}

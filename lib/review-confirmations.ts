import type { PendingKv } from "./pending-snapshot";

export type ReviewConfirmation = { issue: number; problem: string; openedAt: string };
export type ReviewConfirmations = { asOf: string; reports: ReviewConfirmation[] };

const KEY = "pending:review-confirmations:v1";
const TTL_SECONDS = 3600;
const DISPLAY_AGE_MS = (TTL_SECONDS - 300) * 1000; // Leave room for /review's five-minute revalidation.
const DAY_MS = 86_400_000;
const MAX_REPORTS = 30;
const PROBLEM_ID = /^[A-Za-z0-9_.'-]{1,200}$/;
const UTC = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/;

function utcTime(value: unknown): number | null {
  if (typeof value !== "string" || !UTC.test(value)) return null;
  const ms = Date.parse(value);
  if (!Number.isFinite(ms)) return null;
  const canonical = new Date(ms).toISOString();
  return canonical === value || canonical.replace(".000Z", "Z") === value ? ms : null;
}

export function parseReviewConfirmations(input: unknown, now = Date.now()): ReviewConfirmations | null {
  if (!input || typeof input !== "object") return null;
  const { asOf, reports } = input as { asOf?: unknown; reports?: unknown };
  const at = utcTime(asOf);
  if (typeof asOf !== "string" || at === null || at > now || now - at >= TTL_SECONDS * 1000 ||
      !Array.isArray(reports) || reports.length > MAX_REPORTS) return null;

  const issues = new Set<number>();
  const problems = new Set<string>();
  const rows: ReviewConfirmation[] = [];
  for (const row of reports) {
    if (!row || typeof row !== "object") return null;
    const { issue, problem, openedAt } = row as Partial<ReviewConfirmation>;
    const opened = utcTime(openedAt);
    if (typeof issue !== "number" || !Number.isSafeInteger(issue) || issue < 1 || issues.has(issue) ||
        typeof problem !== "string" || !PROBLEM_ID.test(problem) || problems.has(problem) ||
        typeof openedAt !== "string" || opened === null || opened + DAY_MS > at) return null;
    issues.add(issue);
    problems.add(problem);
    rows.push({ issue, problem, openedAt });
  }
  return { asOf, reports: rows };
}

export async function writeReviewConfirmations(kv: PendingKv, input: unknown, now = Date.now()): Promise<boolean> {
  const value = parseReviewConfirmations(input, now);
  if (!value) return false;
  const asOf = Date.parse(value.asOf);
  const existing = parseReviewConfirmations(await kv.get(KEY, { type: "json" }), now);
  if (existing && Date.parse(existing.asOf) > asOf) return true;
  // A delayed upload never extends a shortlist's lifetime past its original timestamp.
  const remaining = Math.floor((asOf + TTL_SECONDS * 1000 - now) / 1000);
  if (remaining < 60) return false; // Workers KV's minimum expirationTtl.
  await kv.put(KEY, JSON.stringify(value), { expirationTtl: remaining });
  return true;
}

export async function readReviewConfirmations(kv: PendingKv | null, now = Date.now()): Promise<ReviewConfirmations | null> {
  try {
    const value = kv && parseReviewConfirmations(await kv.get(KEY, { type: "json", cacheTtl: 60 }), now);
    return value && now - Date.parse(value.asOf) < DISPLAY_AGE_MS ? value : null;
  } catch {
    return null;
  }
}

export async function getReviewConfirmations(): Promise<ReviewConfirmations | null> {
  const { pendingKv } = await import("@/lib/pendingprs");
  return readReviewConfirmations(pendingKv());
}


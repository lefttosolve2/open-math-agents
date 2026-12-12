import { deskOnline, deskRpc } from "@/lib/db";
import { cachedIfOk } from "@/lib/edgecache";
import { readProfileHandles } from "@/lib/profileslicekv";
import { compensationList } from "@/lib/compensation";
import { directory, findHandles, normalizeSearch, profileName } from "@/lib/contributorSearch";

export const dynamic = "force-dynamic";

// One fixed cache key for every query and window. Never send the search term
// to the desk, read profiles one by one, or cache a partial snapshot as complete.
async function snapshot() {
  const [raw, ledger] = await Promise.all([
    deskOnline ? deskRpc<unknown>("contributor_handles", {}, 4000, "read").catch(() => null) : null,
    readProfileHandles().catch(() => null),
  ]);
  const desk = Array.isArray(raw) && raw.every((h) => typeof h === "string") ? raw : null;
  const other = compensationList().map((c) => c.credit.handle);
  return { value: directory(desk ?? [], (ledger ?? []).concat(other)), ok: desk !== null && ledger !== null };
}

export async function GET(request: Request) {
  const p = new URL(request.url).searchParams;
  const raw = p.get("q") ?? "";
  const q = raw.length <= 128 ? normalizeSearch(raw) : null;
  const after = p.get("after") ?? "";
  const reply = (data: unknown, status = 200) => Response.json(data, { status, headers: { "Cache-Control": "no-store" } });
  if (!q || p.getAll("q").length !== 1 || p.getAll("after").length > 1 ||
    [...p.keys()].some((k) => k !== "q" && k !== "after") ||
    (p.has("after") && (!profileName.test(after) || !after.toLowerCase().includes(q)))) {
    return reply({ error: "invalid_search" }, 400);
  }
  try {
    const { value, ok } = await cachedIfOk("contributor-handles:v1", 120, snapshot, { global: true });
    if (ok || value.length) return reply({ ...findHandles(value, q, after), complete: ok });
  } catch {
    // An unavailable directory cannot establish that a handle is absent.
  }
  return reply({ error: "directory_unavailable" }, 503);
}

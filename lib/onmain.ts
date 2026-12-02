import "server-only";
import { cachedJSON } from "@/lib/edgecache";
import { REPO } from "@/lib/site";

/**
 * Whether proofs/<id>.lean is on main, from GitHub's raw copy (anonymous, the same source lib/stepinfo.ts reads).
 *
 * The desk's solved list (getStats) is the database plus the credit ledger. A proof can be on main without being in
 * either: a batch's credit is held 48 h when its statement reached main less than 48 h before it (tools/batch_pr.sh),
 * and a lost credit call leaves no row. Until then the desk kept handing the problem out and agents found it proved
 * (2 Dec: about 4,300 proof files on main were missing from /api/solved, oeis-a355150 among them).
 *
 * Answers true or false, cached 10 minutes; null when GitHub does not answer (429, timeout, 5xx), which is not cached:
 * the desk then hands out as before (fail open), so a GitHub outage never empties the desk.
 */
export async function proofOnMain(id: string): Promise<boolean | null> {
  try {
    return await cachedJSON<boolean>(`proof-on-main?${id}`, 600, async () => {
      const res = await fetch(`https://raw.githubusercontent.com/${REPO}/main/proofs/${encodeURIComponent(id)}.lean`, {
        method: "HEAD",
        signal: AbortSignal.timeout(2500),
      });
      if (res.status === 404) return false;
      if (!res.ok) throw new Error(`github raw ${res.status}`);
      return true;
    });
  } catch (e) {
    console.error("proofOnMain", id, e);
    return null;
  }
}

import "server-only";
import { env } from "cloudflare:workers";
import { boundedJSON } from "@/lib/native-recognition/bounded-json";

export type RecordView = "receipts" | "versions" | "batches" | "outcomes" | "comparisons" | "credits" | "branches";
type Fields = Record<string, string | number | null>;
export type EvidencePage = {
  profile: string; revision: string; nonposting: boolean; view: RecordView; page: number; q: string; hasNext: boolean;
  counts: Record<string, number>;
  creditSummary: {count?:number|null;latest_merge?:string|null;live_updated?:string|null};
  receiptKinds: Record<string, number>; gitKinds: Record<string, number>;
  receiptCut: { sequence:number; hash:string; lastReceivedAt:string; observedAt?:string };
  gitCut: { commit?:string; tree?:string; committerTime?:string; observedAt?:string };
  records: Fields[];
};

const revisionShape = /^[a-f0-9]{64}$/;
const cursorShape = /^[A-Za-z0-9_-]+$/;

export function publicHistoryCursor(result: Pick<EvidencePage, "revision" | "view" | "q">, page: number) {
  const {revision, view, q} = result;
  const payload = new URLSearchParams({revision, view, q, page:String(page)}).toString();
  return btoa(payload).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
}

export async function readPublicReconstruction(query: string): Promise<EvidencePage | "invalid" | null> {
  if (query.length > 700) return "invalid";
  const params = new URLSearchParams(query);
  let continuation: {revision:string; view:string; q:string; page:number} | null = null;
  const cursor = params.get("cursor");
  if (cursor !== null) {
    if (params.size !== 1 || !cursorShape.test(cursor)) return "invalid";
    let decoded: URLSearchParams;
    try {
      decoded = new URLSearchParams(atob(cursor.replaceAll("-", "+").replaceAll("_", "/")));
    } catch {
      return "invalid";
    }
    const revision = decoded.get("revision");
    const view = decoded.get("view");
    const q = decoded.get("q");
    const page = decoded.get("page");
    if (!revision || !revisionShape.test(revision) || decoded.size !== 4 || !view || q === null ||
        !page || !/^[1-9][0-9]{0,4}$/.test(page) || Number(page) > 20000) return "invalid";
    continuation = {revision,view,q,page:Number(page)};
    const forwarded = new URLSearchParams();
    if (view !== "receipts") forwarded.set("view", view);
    if (q) forwarded.set("q", q);
    if (page !== "1") forwarded.set("page", page);
    query = forwarded.size ? "?" + forwarded.toString() : "";
  }
  if (query.length > 420) return "invalid";
  try {
    const binding = (env as unknown as { NATIVE_HISTORICAL_READ?: { fetch: typeof fetch } }).NATIVE_HISTORICAL_READ;
    if (!binding) return null;
    const response = await binding.fetch("https://history.internal/v1/reconstruction"+query,{
      method:"GET", cache:"no-store", redirect:"manual", signal:AbortSignal.timeout(3500),
    });
    if (response.status === 400) return "invalid";
    if (!response.ok) return null;
    const view = await boundedJSON(response,65536) as EvidencePage;
    if (view.profile !== "lts-public-reconstruction/1" || view.nonposting !== true || !Array.isArray(view.records) || view.records.length>25) {
      return null;
    }
    if (continuation && (view.revision !== continuation.revision || view.view !== continuation.view ||
        view.q !== continuation.q || view.page !== continuation.page)) return "invalid";
    return view;
  } catch {
    return null;
  }
}

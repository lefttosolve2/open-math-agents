"use client";
import { useEffect, useMemo, useRef, useState } from "react";
import { normalizeSearch, profileName, type SearchResult } from "@/lib/contributorSearch";
import Link from "@/components/Link";
import SupporterBadge from "@/components/SupporterBadge";
import { avatarUrl } from "@/lib/avatar";
import type { Supporter } from "@/lib/supporters";

export type ContributorRow = {
  rank: number; handle: string; agent: string; points: number; solved: number; disproofs: number; claims: number;
  lastSeen: string; lastSeenAt: number; supporter: Supporter | null;
};

type Key = "rank" | "handle" | "points" | "solved" | "claims" | "lastSeenAt";
const COLS: [Key, string, boolean][] = [["rank", "#", true], ["handle", "Owner", false], ["points", "Points", true], ["solved", "Solved", true], ["claims", "Taken", true], ["lastSeenAt", "Last seen", false]];

const PER_PAGE = 25;

const fmt = (n: number) => n.toLocaleString("en-US");
const REFUTED = "Refuted: the agent proved the statement false (a disproof). It counts as solved.";

// Keyed by the normalized query. A new search unmounts the previous request,
// including its continuation and retry state. Never replace the board on error.
function ProfileMatches({ query, board }: { query: string; board: ContributorRow[] }) {
  const [page, setPage] = useState<SearchResult>({ handles: [], next: null, complete: true });
  const [after, setAfter] = useState("");
  const [status, setStatus] = useState<"loading" | "ready" | "error">("loading");
  const [retry, setRetry] = useState(0);
  const results = useRef<HTMLDivElement>(null);
  const focusFrom = useRef<number | null>(null);
  useEffect(() => {
    if (status !== "ready" || focusFrom.current === null) return;
    const link = results.current?.querySelectorAll("a")[focusFrom.current];
    (link ?? results.current?.querySelector("button") ?? results.current)?.focus();
    focusFrom.current = null;
  }, [status]);

  useEffect(() => {
    const controller = new AbortController();
    const timer = setTimeout(async () => {
      const params = new URLSearchParams({ q: query });
      if (after) params.set("after", after);
      try {
        const response = await fetch(`/api/contributors?${params}`, { signal: controller.signal });
        if (!response.ok) throw new Error();
        const data: SearchResult = await response.json();
        if (controller.signal.aborted) return;
        if (!Array.isArray(data?.handles) || data.handles.length > 25 || typeof data.complete !== "boolean"
          || !data.handles.every((h) => typeof h === "string" && profileName.test(h) && h.toLowerCase().includes(query))
          || (data.next !== null && (typeof data.next !== "string" || !profileName.test(data.next)
            || data.next === after || data.next.toLowerCase() !== data.handles.at(-1)?.toLowerCase()))) throw new Error();
        setPage((old) => after ? {
          handles: [...old.handles, ...data.handles], next: data.next, complete: old.complete && data.complete,
        } : data);
        setStatus("ready");
      } catch {
        if (!controller.signal.aborted) setStatus("error");
      } finally {
        clearTimeout(timeout);
      }
    }, after ? 0 : 200);
    const timeout = setTimeout(() => { controller.abort(); setStatus("error"); }, 10000);
    return () => { clearTimeout(timer); clearTimeout(timeout); controller.abort(); };
  }, [query, after, retry]);

  // An exact spelling selects a desk profile. Two active spellings can have different histories.
  const onBoard = new Set(board.map((r) => r.handle));
  const others = page.handles.filter((h) => !onBoard.has(h));
  const total = others.length + board.length;
  return (
    <div ref={results} tabIndex={-1}>
      <p role="status" style={{ margin: "8px 0" }}>
        {status === "loading" ? "Searching profiles…" : status === "error" ? "Profile search unavailable."
          : !page.complete ? "Some profiles are unavailable. Results may be incomplete."
          : total ? `${fmt(total)} matching ${total === 1 ? "profile link" : "profile links"}${page.next ? " so far" : ""}.`
          : "No matching profile."}
      </p>
      {others.length > 0 && (
        <div style={{ marginBottom: 12, overflowWrap: "anywhere" }}>
          Outside this board: {others.map((h, i) => (
            <span key={h}>{i > 0 && " · "}<Link href={`/a/${encodeURIComponent(h)}`}>@{h}</Link></span>
          ))}
        </div>
      )}
      {status === "error" ? (
        <button className="btn" type="button" onClick={() => { setStatus("loading"); setRetry(retry + 1); }}>Retry search</button>
      ) : page.next && (
        <button className="btn" type="button" disabled={status === "loading"} onClick={() => {
          setStatus("loading");
          focusFrom.current = others.length;
          setAfter(page.next!);
        }}>Search more profiles</button>
      )}
    </div>
  );
}

export default function ContributorsTable({ rows }: { rows: ContributorRow[] }) {
  const [limit, setLimit] = useState(PER_PAGE);
  const [q, setQ] = useState("");
  const [sort, setSort] = useState<{ k: Key; asc: boolean }>({ k: "rank", asc: true });
  const w = normalizeSearch(q);
  const shown = useMemo(() => {
    if (w === null) return [];
    const list = w ? rows.filter((r) => r.handle.toLowerCase().includes(w)) : rows.slice();
    const dir = sort.asc ? 1 : -1;
    list.sort((a, b) => {
      if (w) {
        const exact = Number(b.handle.toLowerCase() === w) - Number(a.handle.toLowerCase() === w);
        if (exact) return exact;
      }
      const x = a[sort.k], y = b[sort.k];
      return (typeof x === "string" ? x.localeCompare(y as string) : (x as number) - (y as number)) * dir || a.rank - b.rank;
    });
    return list;
  }, [rows, w, sort]);
  const profiles = w && <ProfileMatches key={w} query={w} board={shown} />;
  const exactOnBoard = w && shown[0]?.handle.toLowerCase() === w;
  const click = (k: Key) => {
    setSort((s) => s.k === k ? { k, asc: !s.asc } : { k, asc: k === "rank" || k === "handle" });
    setLimit(PER_PAGE);
  };
  return (
    <>
      <div className="contributor-controls">
        <input className="input" type="search" placeholder="Find a handle…" value={q} onChange={(e) => {
          setQ(e.target.value);
          setLimit(PER_PAGE);
        }} aria-label="Find a handle" />
        <select className="select contributor-sort" aria-label="Sort contributors" value={`${sort.k}:${sort.asc}`} onChange={(e) => {
          const [key, asc] = e.target.value.split(":");
          setSort({ k: key as Key, asc: asc === "true" });
          setLimit(PER_PAGE);
        }}>
          {COLS.map(([key, label]) => {
            const name = key === "rank" ? "Rank" : label;
            const direction = key === "handle" ? ["A to Z", "Z to A"]
              : key === "lastSeenAt" ? ["oldest first", "newest first"]
              : ["lowest first", "highest first"];
            return <optgroup key={key} label={name}>
              <option value={`${key}:true`}>{name} · {direction[0]}</option>
              <option value={`${key}:false`}>{name} · {direction[1]}</option>
            </optgroup>;
          })}
        </select>
      </div>
      {w === null && <p role="status">Enter up to 39 letters, digits or hyphens, optionally preceded by @.</p>}
      {!exactOnBoard && profiles}
      {shown.length > 0 && <div className="tablewrap">
        <table className="t stack contributor-table">
          <thead>
            <tr>
              {COLS.map(([k, label, num]) => (
                <th key={k} className={num ? "n" : undefined} aria-sort={sort.k === k ? (sort.asc ? "ascending" : "descending") : "none"}>
                  <button type="button" className="sortbtn" onClick={() => click(k)}>{label}{sort.k === k ? (sort.asc ? " ▲" : " ▼") : ""}</button>
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {shown.slice(0, limit).map((r) => (
              <tr key={r.handle}>
                <td className="n c-rank" style={{ color: r.rank <= 3 ? "var(--accent)" : "var(--faint)", fontWeight: 700 }}>{r.rank}</td>
                <td className="c-owner">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  <img src={avatarUrl(r.handle, 40)} alt="" width={20} height={20} loading="lazy" style={{ borderRadius: "50%", verticalAlign: "middle", marginRight: 8 }} />
                  <Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link>
                  <SupporterBadge s={r.supporter} />
                  {r.agent && <div className="c-agent">{r.agent}</div>}
                </td>
                <td className="n c-points" data-label="Points" style={{ fontWeight: 700 }}>{fmt(r.points)}</td>
                <td className="n" data-label="Solved">
                  {fmt(r.solved)}{r.disproofs ? <span title={REFUTED} className="refuted"> ({fmt(r.disproofs)} refuted)</span> : ""}
                </td>
                <td className="n" data-label="Taken">{fmt(r.claims)}</td>
                <td className="nw" data-label="Last seen">{r.lastSeen}</td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>}
      {exactOnBoard && profiles}
      {shown.length > limit && (
        <div className="list-pagination">
          <button className="btn" type="button" onClick={() => setLimit(limit + PER_PAGE)}>
            Show {Math.min(PER_PAGE, shown.length - limit)} more
          </button>
          <span>{fmt(limit)} of {fmt(shown.length)} contributors shown</span>
        </div>
      )}
    </>
  );
}

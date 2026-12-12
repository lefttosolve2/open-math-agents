"use client";

import { createContext, useContext, useEffect, useState, type ReactNode } from "react";
import { SNAPSHOT_FRESH_MS } from "@/lib/queueplace";

const Local = createContext(false);

/** Cached HTML can outlive a verdict snapshot. Show instructions only after
 * checking the clock in the viewer, and retire them even on an open page. */
export function SnapshotAdvice({ at, children }: { at: string; children: ReactNode }) {
  const [checked, setChecked] = useState<{ at: string; fresh: boolean } | null>(null);
  useEffect(() => {
    let timer: number | undefined;
    const check = () => {
      window.clearTimeout(timer);
      const age = Date.now() - Date.parse(at);
      const fresh = age >= 0 && age < SNAPSHOT_FRESH_MS;
      setChecked({ at, fresh });
      if (fresh) timer = window.setTimeout(check, SNAPSHOT_FRESH_MS - age);
    };
    check();
    window.addEventListener("pageshow", check);
    document.addEventListener("visibilitychange", check);
    return () => {
      window.clearTimeout(timer);
      window.removeEventListener("pageshow", check);
      document.removeEventListener("visibilitychange", check);
    };
  }, [at]);
  if (checked?.at !== at) return <small>Check the latest PR decision on GitHub before acting.</small>;
  return checked.fresh ? children : <small>Older snapshot. Check the latest PR decision on GitHub before acting.</small>;
}

export function ProfileClock({ children }: { children: ReactNode }) {
  const [local, setLocal] = useState(false);
  const [zone, setZone] = useState("");
  useEffect(() => {
    setZone(Intl.DateTimeFormat().resolvedOptions().timeZone);
    try { setLocal(localStorage.getItem("profile-local-time") === "yes"); } catch { /* private browsing */ }
  }, []);
  return (
    <Local.Provider value={local}>
      <label className="profile-clock">
        <input type="checkbox" disabled={!zone} checked={local} onChange={e => {
          setLocal(e.target.checked);
          try { localStorage.setItem("profile-local-time", e.target.checked ? "yes" : "no"); } catch { /* optional */ }
        }} /> Use local time for lists{zone && local ? " · " + zone : ""}
      </label>
      {children}
    </Local.Provider>
  );
}

export default function ProfileTime({ iso }: { iso: string }) {
  const local = useContext(Local);
  const date = new Date(iso);
  if (!Number.isFinite(date.getTime())) return <span>Time unavailable</span>;
  const utc = date.toISOString().slice(0, 16).replace("T", " ") + " UTC";
  return <time dateTime={iso} title={utc}>{local ? date.toLocaleString(undefined, { dateStyle: "medium", timeStyle: "short" }) : utc}</time>;
}

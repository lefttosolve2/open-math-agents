"use client";
import { useEffect, useState } from "react";
import CopyPrompt from "@/components/CopyPrompt";

const FRAGMENT = /^#e=([0-9a-f]{32})$/;

/**
 * The private edit link on the confirmation page (app/submit/[ref]), shown once. The form puts the token in the URL
 * fragment (#e=…), which the browser never sends to the server; this reads it, takes it out of the address bar (so the
 * status link people copy or bookmark never holds it) and keeps it for this tab only, in case the page is reloaded. The
 * server stores only a hash of the token: the link cannot be sent again.
 */
export default function EditLinkOnce({ refId }: { refId: string }) {
  const [token, setToken] = useState<string | null>(null);
  useEffect(() => {
    const slot = `lts-edit-${refId}`;
    const m = FRAGMENT.exec(window.location.hash);
    if (m) {
      setToken(m[1]);
      try { sessionStorage.setItem(slot, m[1]); } catch {}
      window.history.replaceState(null, "", window.location.pathname + window.location.search);
      return;
    }
    try { const kept = sessionStorage.getItem(slot); if (kept && /^[0-9a-f]{32}$/.test(kept)) setToken(kept); } catch {}
  }, [refId]);
  if (!token) return null;
  return <EditLinkBox link={`${window.location.origin}/submit/${refId}/edit?t=${token}`} />;
}

export function EditLinkBox({ link }: { link: string }) {
  return (
    <div className="pp-box grey" style={{ marginTop: 24, maxWidth: 900 }}>
      <h2>Your private edit link</h2>
      <p className="pp-lead" style={{ marginBottom: 16 }}>
        Made a mistake? This link lets you correct your proposal. It is shown only this once and cannot be sent again: copy it now and keep it private.
      </p>
      <CopyPrompt text={link} label="Copy edit link" />
    </div>
  );
}

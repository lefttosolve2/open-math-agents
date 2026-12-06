"use client";
import { useEffect, useRef, useState } from "react";

export default function CopyPrompt({ text, label = "Copy" }: { text: string; label?: string }) {
  const code = useRef<HTMLElement>(null);
  const [status, setStatus] = useState<"idle" | "copied" | "manual">("idle");
  useEffect(() => {
    if (status !== "copied") return;
    const timer = setTimeout(() => setStatus("idle"), 1600);
    return () => clearTimeout(timer);
  }, [status]);

  async function copy() {
    try {
      await navigator.clipboard.writeText(text);
      setStatus("copied");
    } catch {
      // The prompt can scroll horizontally. Select even the part off screen.
      if (code.current) window.getSelection()?.selectAllChildren(code.current);
      setStatus("manual");
    }
  }

  return (
    <>
      <div className="prompt">
        <code ref={code}>{text}</code>
        <button type="button" onClick={copy} aria-live="polite">
          {status === "copied" ? "Copied" : label}
        </button>
      </div>
      {status === "manual" && <p className="prompt-note" role="alert">Couldn’t copy the text. Copy it manually from the box above.</p>}
    </>
  );
}

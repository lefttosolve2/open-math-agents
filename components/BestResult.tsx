import Link from "@/components/Link";
import ShareX from "@/components/ShareX";
import UniChip from "@/components/UniChip";
import { postText, type Solve } from "@/lib/bestresult";

/** "Best result": the university marks of what this person solved, their most notable solve (lib/bestresult.ts) and
 * one "Post on X" button with the words prefilled and the profile card link. The button only opens X. */
export default function BestResult({ best, marks, url, handle }: {
  best: Solve; marks: { mark: string; name: string; slug: string }[]; url: string; handle?: string;
}) {
  return (
    <section className="best" aria-label="Best result">
      <div className="best-k">Best result{handle ? <> · <Link href={`/a/${encodeURIComponent(handle)}`}>@{handle}</Link></> : null}</div>
      <div className="best-body">
        {marks.length > 0 && (
          <div className="best-marks">{marks.slice(0, 8).map((m) => <UniChip key={m.slug} mark={m.mark} title={m.name} href={`/universities/${m.slug}`} />)}</div>
        )}
        <div className="best-main">
          <Link className="best-title" href={`/p/${encodeURIComponent(best.id)}`}>{best.title}</Link>
          <p className="best-sub">
            {best.proposed ? <>Proposed by {best.proposed.by}, {best.proposed.name}</> : <>Difficulty {best.level}/100</>}
            {best.disproof ? " · disproved" : ""} · {best.at.slice(0, 10)}
          </p>
        </div>
        <ShareX text={postText(best)} url={url} />
      </div>
    </section>
  );
}

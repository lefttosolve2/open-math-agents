import Link from "@/components/Link";

/** A university's mark and short name: the "logo" on problem cards, problem pages and profiles. Text only, no image.
 * With href it links to the university's page (never inside a card, which is a link already). */
export default function UniChip({ mark, short, title, href }: { mark: string; short?: string; title?: string; href?: string }) {
  const body = (
    <>
      <span className="uni-mark" aria-hidden="true">{mark}</span>
      {short ? <span className="uni-name">{short}</span> : null}
    </>
  );
  const label = short ? undefined : title;
  return href
    ? <Link className="uni" href={href} title={title} aria-label={label}>{body}</Link>
    : <span className="uni" title={title} role={label ? "img" : undefined} aria-label={label}>{body}</span>;
}

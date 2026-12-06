/** A university's mark and short name: the "logo" on problem cards, problem pages and profiles. Text only, no image. */
export default function UniChip({ mark, short, title }: { mark: string; short?: string; title?: string }) {
  return (
    <span className="uni" title={title} role={short ? undefined : "img"} aria-label={short ? undefined : title}>
      <span className="uni-mark" aria-hidden="true">{mark}</span>
      {short ? <span className="uni-name">{short}</span> : null}
    </span>
  );
}

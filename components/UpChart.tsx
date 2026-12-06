/** Running totals as step lines that only go up (lib/erdoscore.ts upSeries). Inline SVG, no chart library; a wide and
 * a narrow drawing, one shown per screen width (.vw-lg / .vw-sm). */
type Series = { label: string; points: { day: string; n: number }[]; cls: string };

const DAY = 86_400_000;
const fmt = (n: number) => n.toLocaleString("en-US");
const label = (t: number) => new Date(t).toLocaleDateString("en-US", { month: "short", year: "2-digit", timeZone: "UTC" });

function Svg({ series, end, W, H, every }: { series: Series[]; end: string; W: number; H: number; every: number }) {
  const m = { l: 44, r: 16, t: 14, b: 28 };
  const all = series.flatMap((s) => s.points);
  const t0 = Math.min(...all.map((p) => Date.parse(p.day))), t1 = Math.max(Date.parse(end), ...all.map((p) => Date.parse(p.day))) + DAY;
  const max = Math.max(1, ...all.map((p) => p.n));
  const step = [1, 2, 5].flatMap((k) => [k, k * 10, k * 100, k * 1000]).sort((a, b) => a - b).find((s) => s * 4 >= max) ?? max;
  const ticks = Array.from({ length: Math.ceil(max / step) + 1 }, (_, i) => i * step);
  const yMax = ticks[ticks.length - 1];
  const x = (t: number) => m.l + ((t - t0) / (t1 - t0)) * (W - m.l - m.r);
  const y = (v: number) => H - m.b - (v / yMax) * (H - m.t - m.b);
  const months: number[] = [];
  const s0 = new Date(t0);
  for (let k = 1; ; k += every) {
    const t = Date.UTC(s0.getUTCFullYear(), s0.getUTCMonth() + k, 1);
    if (t > t1) break;
    months.push(t);
  }
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="upchart" role="img" aria-label={series.map((s) => `${s.label}: ${fmt(s.points.at(-1)?.n ?? 0)}`).join("; ")}>
      {ticks.map((v) => (
        <g key={v}>
          <line x1={m.l} x2={W - m.r} y1={y(v)} y2={y(v)} className={v ? "grid" : "base"} />
          <text x={m.l - 8} y={y(v) + 4} textAnchor="end" className="tick">{fmt(v)}</text>
        </g>
      ))}
      {months.map((t) => <text key={t} x={x(t)} y={H - 8} textAnchor="middle" className="tick">{label(t)}</text>)}
      {series.map((s) => {
        if (!s.points.length) return null;
        let d = `M${x(Date.parse(s.points[0].day))},${y(0)}`;
        for (const p of s.points) d += `H${x(Date.parse(p.day))}V${y(p.n)}`;
        d += `H${x(t1)}`;
        return <g key={s.label} className={s.cls}><path d={d} className="line" /></g>;
      })}
    </svg>
  );
}

export default function UpChart({ series, end }: { series: Series[]; end: string }) {
  if (!series.some((s) => s.points.length)) return null;
  return (
    <figure className="upfig">
      <div className="vw-lg"><Svg series={series} end={end} W={760} H={260} every={3} /></div>
      <div className="vw-sm"><Svg series={series} end={end} W={360} H={230} every={6} /></div>
      <figcaption className="upkey">
        {series.map((s) => <span key={s.label} className={s.cls}><i aria-hidden="true" />{s.label}: <b>{fmt(s.points.at(-1)?.n ?? 0)}</b></span>)}
      </figcaption>
    </figure>
  );
}

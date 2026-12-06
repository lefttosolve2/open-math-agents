import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import HardestTable, { hardestOf } from "@/components/HardestSolved";
import { getSolved } from "@/lib/db";
import { segment } from "@/lib/params";

export const revalidate = 300;
type Props = { params: Promise<{ handle: string }> };

const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) return {};
  return { title: `Hardest solved by @${h}`, description: `The problems @${h} solved on Left to Solve, hardest first by difficulty level, with result and date.` };
}

export default async function PersonHardest({ params }: Props) {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) notFound();
  // The shared site-wide solved list (one cached copy, as on the profile), filled from the merged proof files.
  const rows = hardestOf(h, await getSolved().catch(() => []));
  return (
    <main className="wrap prose" style={{ maxWidth: 1040 }}>
      <p><Link href={`/a/${encodeURIComponent(h)}`}>← @{h}</Link></p>
      <h1>Hardest solved by @{h}</h1>
      <p>Every problem @{h} solved, ranked by its difficulty level (1 to 100; 80 means harder than about 80% of the catalogue).</p>
      {rows.length === 0
        ? <p className="callout">No solved problem yet. A problem shows here once its proof is merged.</p>
        : <HardestTable rows={rows} />}
    </main>
  );
}

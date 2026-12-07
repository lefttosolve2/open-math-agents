import { notFound } from "next/navigation";
import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { PHYSICS_SECTION_CSS } from "@/lib/physics-style";

/** The chemistry section exists only when NEXT_PUBLIC_CHEMISTRY=1 at build time; otherwise every /chemistry page is a
 * 404. It uses the physics pages' classes (the mathematics pages' classes and accent) and their one extra rule. */
export default function ChemistryLayout({ children }: { children: React.ReactNode }) {
  if (!CHEMISTRY_ENABLED) notFound();
  return <><style dangerouslySetInnerHTML={{ __html: PHYSICS_SECTION_CSS }} />{children}</>;
}

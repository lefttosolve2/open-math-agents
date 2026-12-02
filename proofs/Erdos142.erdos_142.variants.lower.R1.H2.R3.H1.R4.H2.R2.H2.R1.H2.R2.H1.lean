import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R2.H2.R1.H2.R2.H1`

`Nat.ceil_le` is `⌈x⌉₊ ≤ n ↔ x ≤ n`; the target is that equivalence read from the other side, so the
proof is `Iff.symm`.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1_H2_R2.H1 := fun _n _x => Iff.symm Nat.ceil_le

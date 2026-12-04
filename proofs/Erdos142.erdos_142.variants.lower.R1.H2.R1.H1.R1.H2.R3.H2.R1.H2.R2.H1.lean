import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R2.H1`

This is `Nat.le_floor_iff`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2.H1 :=
  fun _ _ hx => (Nat.le_floor_iff hx).symm

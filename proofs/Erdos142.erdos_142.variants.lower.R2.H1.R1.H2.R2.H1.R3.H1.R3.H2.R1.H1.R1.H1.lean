import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R1.H1.R1.H1

Follows directly from `ternary_lift` proved in the reduction module.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1.ternary_lift

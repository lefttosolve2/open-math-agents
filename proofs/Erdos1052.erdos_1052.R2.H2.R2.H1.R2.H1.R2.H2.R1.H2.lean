import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H2.R1.H2

Credit: @DPS0340
-/

namespace ProofR2H2R2H1R2H1R2H2R1H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H2 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

end ProofR2H2R2H1R2H1R2H2R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H2 :=
  ProofR2H2R2H1R2H1R2H2R1H2.h2

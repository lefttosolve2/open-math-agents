import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H2

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R1H1R1H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro n hpos
  have h := Nat.factorization_prod_pow_eq_self hpos.ne'
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

end Proof1052R2H2R3H2R2H2R1H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H2 :=
  Proof1052R2H2R3H2R2H2R1H1R1H2.h2

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H2.R1.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H2 := by
  intro n hn
  have h0 : n ≠ 0 := Nat.ne_of_gt hn
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self h0

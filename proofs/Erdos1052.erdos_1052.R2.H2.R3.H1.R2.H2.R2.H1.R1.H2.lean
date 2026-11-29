import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R1.H2
-- Credit: @dogaozden

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1.H2 := by
  intro n hn
  rw [← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self hn.ne'


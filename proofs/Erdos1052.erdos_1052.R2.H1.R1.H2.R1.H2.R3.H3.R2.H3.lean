import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3.H3.R2
-- Credit: @brunopjacob

/-! For `a ≥ 1` the power `2 ^ a` is even, so `1 + 2 ^ a` is odd and 2 does not divide it. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2.H3 := by
  intro a ha
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = x at h2 ⊢
  refine ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), ?_⟩
  rw [Nat.odd_iff]
  omega

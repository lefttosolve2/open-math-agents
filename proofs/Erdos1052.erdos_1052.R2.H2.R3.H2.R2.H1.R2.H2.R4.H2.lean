import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R4.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R4
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4_H2

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4.H2
  intro q h5
  obtain ⟨k, hk⟩ := h5
  have hs : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  set c := ordCompl[2] (1 + q) with hc
  rw [hk] at hs
  rw [← hs, Nat.mul_mod, pow_mul, Nat.pow_mod]
  norm_num

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4.H2 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4_H2.leaf

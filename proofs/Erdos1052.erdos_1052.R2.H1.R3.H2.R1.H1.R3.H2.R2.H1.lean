import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1
  intro s hs
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    have h := hs p hp
    have hp' : (0 : ℚ) < p := by exact_mod_cast h
    apply one_div_le_one_div_of_le hp'
    linarith
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have h := hs p hp
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast h
    have hp0 : (0 : ℚ) < p := by linarith
    rw [show (2 : ℚ) * (1 / ((p : ℚ) + 1)) = 2 / ((p : ℚ) + 1) by ring]
    first
    | (rw [div_le_div_iff₀ hp0 (by linarith)]; linarith)
    | (rw [div_le_div_iff hp0 (by linarith)]; linarith)

end ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2_H1.leaf

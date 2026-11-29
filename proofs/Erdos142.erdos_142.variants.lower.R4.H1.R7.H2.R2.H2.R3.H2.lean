import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2
  intro p x hp h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hl : 1 < Real.log p := by
    rw [Real.lt_log_iff_exp_lt hp0]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have e1 : Real.log p ^ (3 : ℝ) = (Real.log p) ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : Real.log p ^ (1 + (1 : ℝ)) = (Real.log p) ^ (2 : ℕ) := by
    rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1] at h
  rw [e2]
  have hx : x ≤ p / (Real.log p) ^ 3 := by
    have := mul_le_mul_of_nonneg_right h hp0.le
    rwa [div_mul_cancel₀ x hp0.ne', one_div_mul_eq_div] at this
  have hL2 : (0 : ℝ) < (Real.log p) ^ 2 := by positivity
  have h23 : (Real.log p) ^ 2 ≤ (Real.log p) ^ 3 := by
    have : (Real.log p) ^ 3 = (Real.log p) ^ 2 * Real.log p := by ring
    rw [this]; nlinarith
  refine le_trans hx ?_
  first
  | exact div_le_div_of_nonneg_left hp0.le hL2 h23
  | (rw [div_le_div_iff₀ (by positivity) hL2]; nlinarith)

end ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2 := ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H2.leaf

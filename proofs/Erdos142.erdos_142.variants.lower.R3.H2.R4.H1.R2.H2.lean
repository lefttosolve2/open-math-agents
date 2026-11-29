import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R2
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H2
  intro b C c ε hb hC hc hε
  have hL : 0 < Real.log b := Real.log_pos hb
  have hkpos : 0 < c * Real.log b ^ ε := mul_pos hc (Real.rpow_pos_of_pos hL ε)
  have ho := (isLittleO_log_rpow_atTop hε).comp_tendsto tendsto_natCast_atTop_atTop
  have h1 := ho.bound (by positivity : (0:ℝ) < (c * Real.log b ^ ε) / 4)
  have hK : Filter.Tendsto (fun j : ℕ => ((j:ℝ)) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, hK.eventually_ge_atTop (2 * |Real.log C| / (c * Real.log b ^ ε)),
    Filter.eventually_ge_atTop 1] with j hj hj2 hj1
  have hj1' : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have hjpos : (0:ℝ) < j := by linarith
  have hlogj : 0 ≤ Real.log j := Real.log_nonneg hj1'
  have hjε : 0 < (j:ℝ) ^ ε := Real.rpow_pos_of_pos hjpos ε
  simp only [Function.comp_apply, Real.norm_eq_abs] at hj
  rw [abs_of_nonneg hlogj, abs_of_nonneg hjε.le] at hj
  have e1 : 2 * |Real.log C| ≤ (c * Real.log b ^ ε) * (j:ℝ) ^ ε := by
    first
    | exact (div_le_iff₀' hkpos).mp hj2
    | exact (div_le_iff' hkpos).mp hj2
    | (have := mul_le_mul_of_nonneg_left hj2 hkpos.le; rwa [mul_div_cancel₀ _ hkpos.ne'] at this)
  have hsplit : ((j:ℝ) * Real.log b) ^ ε = (j:ℝ) ^ ε * Real.log b ^ ε := Real.mul_rpow hjpos.le hL.le
  have hkey : Real.log C + 2 * Real.log j ≤ c * ((j:ℝ) * Real.log b) ^ ε := by
    rw [hsplit]
    have := le_abs_self (Real.log C)
    have hr : c * ((j:ℝ) ^ ε * Real.log b ^ ε) = (c * Real.log b ^ ε) * (j:ℝ) ^ ε := by ring
    rw [hr]
    nlinarith
  have he : ((j:ℝ) ^ 2)⁻¹ = Real.exp (-(2 * Real.log j)) := by
    rw [Real.exp_neg, show (2:ℝ) * Real.log j = Real.log j + Real.log j by ring, Real.exp_add,
      Real.exp_log hjpos, sq]
  rw [he]
  conv_lhs => rw [← Real.exp_log hC]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H2 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2_H2.leaf

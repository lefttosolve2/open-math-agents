import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H1
  intro C c A hC hc hA
  have hA1 : 0 < A - 1 := by linarith
  have hu : Filter.Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := hu.eventually (Filter.eventually_ge_atTop 1)
  have h2 := hu.eventually ((tendsto_rpow_atTop hA1).eventually
    (Filter.eventually_ge_atTop ((3 + |Real.log C|) / c)))
  filter_upwards [h1, h2] with p hp1 hp2
  have hlog0 : 0 ≤ Real.log (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hlogp : 0 < Real.log (p : ℝ) := by
    rcases hlog0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hp1; linarith
  rw [Real.rpow_def_of_pos hlogp 3, one_div, ← Real.exp_neg]
  set u := Real.log (Real.log (p : ℝ)) with hudef
  have hu0 : u ≠ 0 := by linarith
  have hsplit : u ^ A = u ^ (A - 1) * u := by
    rw [← Real.rpow_add_one hu0]; ring_nf
  have hv : 3 + |Real.log C| ≤ u ^ (A - 1) * c := (div_le_iff₀ hc).mp hp2
  rw [show C = Real.exp (Real.log C) from (Real.exp_log hC).symm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hsplit]
  have hu1 : 0 ≤ u - 1 := by linarith
  nlinarith [le_abs_self (Real.log C), abs_nonneg (Real.log C),
    mul_nonneg (sub_nonneg.mpr hv) (by linarith : (0 : ℝ) ≤ u),
    mul_nonneg (abs_nonneg (Real.log C)) hu1]

end ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H1.leaf

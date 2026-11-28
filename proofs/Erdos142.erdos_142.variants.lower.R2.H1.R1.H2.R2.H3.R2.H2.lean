import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2

/-! Absorb the geometric base into the exponential rate and compare with a p-series. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2.H2 := by
  intro C c e _ hc he
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have hrate : 0 < c * log 4 ^ e := mul_pos hc (rpow_pos_of_pos hlog _)
  have growth := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have compare := (isLittleO_exp_neg_mul_rpow_atTop hrate (-2 / e)).comp_tendsto growth
  refine (summable_of_isBigO_nat' (summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)) ?_).mul_left C
  refine (compare.congr (fun j => ?_) (fun j => ?_)).isBigO
  · change exp (-(c * log 4 ^ e) * (j : ℝ) ^ e) = exp (-c * ((j : ℝ) * log 4) ^ e)
    rw [mul_rpow (Nat.cast_nonneg _) hlog.le]
    congr 1
    ring
  · change ((j : ℝ) ^ e) ^ (-2 / e) = (j : ℝ) ^ (-2 : ℝ)
    rw [← rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ he.ne']

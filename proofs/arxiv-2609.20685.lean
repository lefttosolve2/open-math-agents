import OMAStatements.S_arxiv_2609_20685

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685.main := by
  intro N _ s ω hs hω u v hu hv
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  have hden_pos : 0 < ω ^ 2 - s i ^ 2 := by
    nlinarith [hs i, hω i]
  have hnum_nonneg : 0 ≤ s i / (ω ^ 2 - s i ^ 2) := div_nonneg (hs i) hden_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnum_nonneg]
  have hinner : ‖inner ℂ (u i) (v i)‖ ≤ 1 := by
    calc ‖inner ℂ (u i) (v i)‖ ≤ ‖u i‖ * ‖v i‖ := norm_inner_le_norm _ _
      _ = 1 * 1 := by rw [hu.1 i, hv.1 i]
      _ = 1 := one_mul 1
  calc (s i / (ω ^ 2 - s i ^ 2)) * ‖inner ℂ (u i) (v i)‖
      ≤ (s i / (ω ^ 2 - s i ^ 2)) * 1 := mul_le_mul_of_nonneg_left hinner hnum_nonneg
    _ = s i / (ω ^ 2 - s i ^ 2) := mul_one _
    _ ≤ ω / (ω ^ 2 - s i ^ 2) := div_le_div_of_nonneg_right (hω i).le hden_pos.le

import OMAStatements.S_mo_150291

open Filter MeasureTheory OMA.S_mo_150291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150291.main) := by
  intro h
  have hle : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto (h 1 zero_lt_one) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    simp only [one_pow, div_one]
    have hscale : -(1 : ℝ) / Real.pi < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_one) Real.pi_pos
    have hsqrt : 0 < Real.sqrt (2 / u) :=
      Real.sqrt_pos.2 (div_pos (by norm_num) (zero_lt_one.trans hu))
    have hden := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hscale hsqrt) (Real.log_pos hu)
    apply div_nonpos_of_nonneg_of_nonpos _ hden.le
    unfold gaussHalf
    exact integral_nonneg (fun _ => by positivity)
  exact (not_le_of_gt zero_lt_one) hle

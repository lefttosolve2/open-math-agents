import OMAStatements.S_mo_81842

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w _ h hw hwa
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (hw.const_mul _) hwa
    filter_upwards [h] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx.2.1)) hx.2.2
  · apply integral_mono_ae hwa hw
    filter_upwards [h] with x hx
    have he : Real.exp (-a x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hx.1)
    calc
      _ ≤ 1 * w x := mul_le_mul_of_nonneg_right he hx.2.2
      _ = _ := one_mul _

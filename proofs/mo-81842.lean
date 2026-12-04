import OMAStatements.S_mo_81842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht h hw hint
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae (hw.const_mul _) hint
    filter_upwards [h] with x hx
    have h1 : Real.exp (-t) ≤ Real.exp (-a x) := Real.exp_le_exp.mpr (by linarith [hx.2.1])
    exact mul_le_mul_of_nonneg_right h1 hx.2.2
  · apply MeasureTheory.integral_mono_ae hint hw
    filter_upwards [h] with x hx
    have h1 : Real.exp (-a x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    calc Real.exp (-a x) * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right h1 hx.2.2
      _ = w x := one_mul _

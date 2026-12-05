import OMAStatements.S_mo_81842

-- Problem: mo-81842
-- Upstream: formal-conjectures statements/mo-81842.lean (declaration OMA.S_mo_81842.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Pointwise exp(-t) w <= exp(-a) w <= w almost everywhere (a in [0,t], w >= 0); integrate with integral_mono_ae.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht h hw hw'
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_ae (hw.const_mul _) hw' ?_
    filter_upwards [h] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2.1])) hx.2.2
  · refine MeasureTheory.integral_mono_ae hw' hw ?_
    filter_upwards [h] with x hx
    have h1 : Real.exp (-a x) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hx.1])
    calc Real.exp (-a x) * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right h1 hx.2.2
      _ = w x := one_mul _

import OMAStatements.S_mo_270683

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨fun x y hxy => ?_, fun x hx => ⟨by nlinarith, by linarith, by linarith [Real.sqrt_nonneg x]⟩, ?_⟩
  · show a * x - 1 < a * y - 1
    nlinarith
  · have h : Filter.Tendsto (fun x : ℝ => a - x⁻¹) Filter.atTop (nhds (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [sub_div, mul_div_assoc, div_self hx.ne', mul_one, one_div]

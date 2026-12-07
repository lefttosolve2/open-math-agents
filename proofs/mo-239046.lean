import OMAStatements.S_mo_239046

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hc : Filter.Tendsto (fun r : ℝ => Real.cosh (r / 2)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun r => ?_)
      ((Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).atTop_div_const
        (by norm_num : (0:ℝ) < 2))
    simp only [Function.comp, id]
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(r / 2))
    linarith
  have h : ∀ᶠ r in Filter.atTop, (Real.cosh (r / 2))⁻¹ ^ 4 = (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4 := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    have hs : Real.sinh (r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
    have hch : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h2 := Real.sinh_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h2
    rw [h2]
    field_simp
  refine Filter.Tendsto.congr' h ?_
  have := hc.inv_tendsto_atTop.pow 4
  simpa using this

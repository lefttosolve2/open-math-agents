import OMAStatements.S_mo_451397

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_451397.main := by
  refine ⟨Real.pi, 1, Real.sin, Real.pi_pos, zero_lt_one, Real.contDiff_sin,
    Real.sin_zero, Real.sin_pi, ?_, ?_, ?_⟩
  · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two]
    norm_num
  · intro x _
    simp [Real.deriv_sin, Real.deriv_cos]
  · intro α hα hsin
    have hpower : IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioo 0 Real.pi) volume := by
      have hmeas : Measurable (fun x : ℝ => x ^ (-α)) := by fun_prop
      apply hsin.mono' hmeas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), abs_of_pos hs]
      exact Real.rpow_le_rpow_of_nonpos hs (Real.sin_le hx.1.le) (neg_nonpos.mpr hα.le)
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mp hpower
    linarith

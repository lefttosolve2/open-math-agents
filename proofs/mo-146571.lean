import OMAStatements.S_mo_146571

open MeasureTheory OMA.S_mo_146571

theorem OMA.solution : type_of% @OMA.S_mo_146571.main := by
  intro Ω _ f g hf hg hfp hgp
  have hformula (ω : Ω) : logMean f g ω =
      if f ω = g ω then f ω else (f ω - g ω) / (Real.log (f ω) - Real.log (g ω)) := by
    unfold logMean
    by_cases h : f ω = g ω
    · simp [h, ne_of_gt (hgp ω)]
    · rw [if_neg h, intervalIntegral.integral_const_mul]
      let c := Real.log (f ω / g ω)
      have hc : c = Real.log (f ω) - Real.log (g ω) :=
        Real.log_div (hfp ω).ne' (hgp ω).ne'
      have hcn : c ≠ 0 := by
        rw [hc, sub_ne_zero]
        exact fun hh => h (Real.strictMonoOn_log.injOn (hfp ω) (hgp ω) hh)
      have hi := intervalIntegral.mul_integral_comp_mul_left
        (a := (0 : ℝ)) (b := 1) (c := c) (f := Real.exp)
      rw [mul_zero, mul_one, integral_exp, Real.exp_zero, Real.exp_log
        (div_pos (hfp ω) (hgp ω))] at hi
      rw [← hc]
      change g ω * (∫ t in (0 : ℝ)..1, Real.exp (c * t)) = (f ω - g ω) / c
      apply (eq_div_iff hcn).2
      calc
        g ω * (∫ t in (0 : ℝ)..1, Real.exp (c * t)) * c =
            g ω * (c * ∫ t in (0 : ℝ)..1, Real.exp (c * t)) := by ring
        _ = f ω - g ω := by rw [hi]; field_simp [(hgp ω).ne']
  refine ⟨?_, hformula⟩
  convert Measurable.ite (measurableSet_eq_fun hf hg) hf ((hf.sub hg).div
    ((Real.measurable_log.comp hf).sub (Real.measurable_log.comp hg))) using 1
  exact funext hformula

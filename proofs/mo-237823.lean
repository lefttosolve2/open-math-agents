import OMAStatements.S_mo_237823

open Complex

private theorem reflected_diff {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f (star z)) :
    DifferentiableAt ℂ (fun w => f (star w)) z ↔ deriv f (star z) = 0 := by
  let g : ℂ → ℂ := fun w => f (star w)
  have hreal : HasFDerivAt g
      (((fderiv ℂ f (star z)).restrictScalars ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt
  constructor
  · intro hg
    have he := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique hreal
    have h1 := congrArg (fun l : ℂ →L[ℝ] ℂ => l 1) he
    have hI := congrArg (fun l : ℂ →L[ℝ] ℂ => l Complex.I) he
    rw [← toSpanSingleton_deriv] at h1 hI
    simp at h1 hI
    rw [h1] at hI
    have hz : I * (deriv f (star z) + deriv f (star z)) = 0 := by
      simpa only [mul_add, starRingEnd_apply] using eq_neg_iff_add_eq_zero.mp hI
    have hz' := (mul_eq_zero.mp hz).resolve_left I_ne_zero
    linear_combination hz' / 2
  · intro hz
    have hf0 : fderiv ℂ f (star z) = 0 := by rw [← toSpanSingleton_deriv, hz]; simp
    rw [hf0, ContinuousLinearMap.restrictScalars_zero, ContinuousLinearMap.zero_comp] at hreal
    have hg : HasFDerivAt g (0 : ℂ →L[ℂ] ℂ) z := by
      apply hasFDerivAt_iff_isLittleO.2
      simpa only [zero_apply, sub_zero] using
        (hasFDerivAt_iff_isLittleO.1 hreal)
    exact hg.differentiableAt

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hf hg hne hneref F
  constructor
  · dsimp [F]
    have hstar : (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := star_star z
    rw [hstar]
    field_simp
    exact div_self hneref
  · rw [← reflected_diff hg]
    constructor
    · intro hF
      have h : DifferentiableAt ℂ (fun w => f w / F w) z :=
        hf.div hF (div_ne_zero hne hneref)
      apply h.congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually_ne hne] with w hw
      simp [F, hw]
    · intro h
      exact hf.div h hneref

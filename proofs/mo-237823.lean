import OMAStatements.S_mo_237823

-- Problem: mo-237823
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hz hzs h0 h0s F
  have hss : star (star z) = z := star_star z
  set g : ℂ → ℂ := fun w => f (star w) with hg
  have hgeq : g = f ∘ (Complex.conjCLE : ℂ → ℂ) := by
    funext w
    show f (star w) = f (Complex.conjCLE w)
    rw [Complex.conjCLE_apply, starRingEnd_apply]
  have hconj : HasFDerivAt (𝕜 := ℝ) (Complex.conjCLE : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have hcz : Complex.conjCLE z = star z := by
    rw [Complex.conjCLE_apply, starRingEnd_apply]
  have hfR : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (star z)).restrictScalars ℝ) (Complex.conjCLE z) := by
    rw [hcz]
    exact hzs.hasFDerivAt.restrictScalars ℝ
  have hgR : HasFDerivAt (𝕜 := ℝ) g
      (((fderiv ℂ f (star z)).restrictScalars ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    rw [hgeq]
    exact hfR.comp z hconj
  have hFz : F z ≠ 0 := div_ne_zero h0 h0s
  refine ⟨?_, ?_⟩
  · show f z / f (star z) * (f (star z) / f (star (star z))) = 1
    rw [hss]
    field_simp
  have h1 : DifferentiableAt ℂ F z ↔ DifferentiableAt ℂ g z := by
    constructor
    · intro hFd
      have hq : DifferentiableAt ℂ (fun w => f w / F w) z := hz.div hFd hFz
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [hz.continuousAt.eventually_ne h0] with w hw
      show f (star w) = f w / (f w / f (star w))
      by_cases hgw : f (star w) = 0
      · rw [hgw, div_zero, div_zero]
      · field_simp
    · intro hgd
      exact hz.div hgd h0s
  rw [h1]
  constructor
  · intro hgd
    have hgC : HasFDerivAt (𝕜 := ℝ) g ((fderiv ℂ g z).restrictScalars ℝ) z :=
      hgd.hasFDerivAt.restrictScalars ℝ
    have huniq := hgC.unique hgR
    have e1 : fderiv ℂ g z 1 = fderiv ℂ f (star z) 1 := by
      have := DFunLike.congr_fun huniq 1
      simpa using this
    have eI : fderiv ℂ g z Complex.I = fderiv ℂ f (star z) (-Complex.I) := by
      have := DFunLike.congr_fun huniq Complex.I
      simpa using this
    have a1 : fderiv ℂ g z Complex.I = Complex.I * fderiv ℂ g z 1 := by
      have := map_smul (fderiv ℂ g z) Complex.I (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at this
      exact this
    have a2 : fderiv ℂ f (star z) (-Complex.I) = -Complex.I * fderiv ℂ f (star z) 1 := by
      have := map_smul (fderiv ℂ f (star z)) (-Complex.I) (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at this
      exact this
    have hc : deriv f (star z) = fderiv ℂ f (star z) 1 := rfl
    rw [hc]
    rw [a1, a2, e1] at eI
    have h2 : (2 * Complex.I) * fderiv ℂ f (star z) 1 = 0 := by linear_combination eI
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact h
  · intro hc
    have hDf : fderiv ℂ f (star z) = 0 := by
      apply ContinuousLinearMap.ext_ring
      show fderiv ℂ f (star z) 1 = 0
      exact hc
    rw [hDf] at hgR
    have hR0 : HasFDerivAt (𝕜 := ℝ) g (0 : ℂ →L[ℝ] ℂ) z := by simpa using hgR
    have hC : HasFDerivAt (𝕜 := ℂ) g (0 : ℂ →L[ℂ] ℂ) z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hR0 ⊢
      simpa using hR0
    exact hC.differentiableAt

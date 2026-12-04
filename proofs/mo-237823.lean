import OMAStatements.S_mo_237823

open Filter Complex

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hf hc hfn hcn
  let g := fun w : ℂ => f (star w)
  let F := fun w : ℂ => f w / g w
  have hg : g z ≠ 0 := hcn
  change F z * F (star z) = 1 ∧ (DifferentiableAt ℂ F z ↔ deriv f (star z) = 0)
  constructor
  · simp only [F, g, star_star]
    field_simp [hfn, hcn]
  have hconj : HasFDerivAt (fun w : ℂ => star w) Complex.conjCLE.toContinuousLinearMap z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  let L := ((fderiv ℂ f (star z)).restrictScalars ℝ).comp Complex.conjCLE.toContinuousLinearMap
  have hgd : HasFDerivAt g L z := (hc.hasFDerivAt.restrictScalars ℝ).comp z hconj
  have happly (w : ℂ) : L w = (star w) * deriv f (star z) := by
    change fderiv ℂ f (star z) (star w) = _
    rw [hc.hasDerivAt.hasFDerivAt.fderiv]
    simp [smul_eq_mul]
  have he : DifferentiableAt ℂ g z ↔ deriv f (star z) = 0 := by
    rw [differentiableAt_complex_iff_differentiableAt_real]
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    simp only [hi, hgd.differentiableAt, true_and, hgd.fderiv, happly, star_one,
      one_mul, smul_eq_mul]
    constructor
    · intro h
      have hz : (2 * Complex.I) * deriv f (star z) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hz).resolve_left (by simp [Complex.I_ne_zero])
    · intro h
      rw [h]
      simp
  rw [← he]
  constructor
  · intro h
    have hn : F z ≠ 0 := div_ne_zero hfn hg
    have hq := hf.div h hn
    apply hq.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually_ne hfn, hgd.continuousAt.eventually_ne hg] with w hw hw'
    simp [F, div_div_eq_mul_div, hw, hw']
  · intro h
    exact hf.div h hg

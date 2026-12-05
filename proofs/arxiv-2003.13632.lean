import OMAStatements.S_arxiv_2003_13632

open Filter OMA.S_arxiv_2003_13632
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  let u (c : ℝ) := Real.sqrt (Real.exp c - 1)
  have expSubPos {c : ℝ} (hc : 0 < c) : 0 < Real.exp c - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)
  have expRatio : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have sqrtRatio : Tendsto (fun c : ℝ => u c / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp expRatio
    rw [Real.sqrt_one] at h
    refine h.congr' (eventually_nhdsWithin_of_forall ?_)
    intro c hc
    exact Real.sqrt_div (expSubPos hc).le c
  have expLimit : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Real.exp_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_exp.tendsto (0 : ℝ)) :
        Tendsto Real.exp (𝓝[>] 0) (𝓝 (Real.exp 0)))
  have uLimit : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (expLimit.sub_const 1)
    rw [sub_self, Real.sqrt_zero] at h
    exact h
  have uRight : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨uLimit, eventually_nhdsWithin_of_forall ?_⟩
    intro c hc
    exact Real.sqrt_pos.mpr (expSubPos hc)
  have arctanRatio : Tendsto (fun t : ℝ => Real.arctan t / t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul, div_eq_inv_mul,
      zero_pow two_ne_zero, add_zero, inv_one, one_mul] using
      (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
  constructor
  · have h := (arctanRatio.comp uRight).mul sqrtRatio
    rw [one_mul] at h
    refine h.congr' (eventually_nhdsWithin_of_forall ?_)
    intro c hc
    have hu : u c ≠ 0 := (Real.sqrt_pos.mpr (expSubPos hc)).ne'
    change Real.arctan (u c) / u c * (u c / Real.sqrt c) = baseAngle c / (2 * Real.sqrt c)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hu, baseAngle, mul_div_mul_left _ _ two_ne_zero]
  · have h := sqrtRatio.mul (uLimit.add (Real.continuous_sqrt.continuousAt.tendsto.comp expLimit))
    rw [Real.sqrt_one, zero_add, one_mul] at h
    refine h.congr' (Eventually.of_forall fun c => ?_)
    change u c / Real.sqrt c * (u c + Real.sqrt (Real.exp c)) = slitLength c / (2 * Real.sqrt c)
    rw [div_mul_eq_mul_div, slitLength, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

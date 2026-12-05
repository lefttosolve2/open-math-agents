import OMAStatements.S_mo_483191

open MeasureTheory Set OMA.S_mo_483191
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f he hcont hf hF
  let F : ℝ → ℂ := fun y => ↑(f y)
  let H (t : ℝ) := (𝓕 F t).re
  let G (x : ℝ) := ∫ t in Iic x, H t
  let kernel (t y : ℝ) := f y * Real.cos (2 * Real.pi * y * t)
  have hFc : Integrable F := Complex.ofRealCLM.integrable_comp hf
  have hH : Integrable H := Complex.reCLM.integrable_comp hF
  let e (t y : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) • F y
  have hI (t : ℝ) : Integrable (e t) := by
    apply hFc.norm.mono' (by
      have h : Continuous (e t) := by unfold e F; fun_prop
      exact h.aestronglyMeasurable)
    filter_upwards with y
    change ‖Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) • F y‖ ≤ ‖F y‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcos (t : ℝ) : H t = ∫ y, kernel t y := by
    dsimp [H]
    rw [Real.fourier_real_eq_integral_exp_smul]
    change Complex.reCLM (∫ y, e t y) = _
    rw [← Complex.reCLM.integral_comp_comm (hI t)]
    apply integral_congr_ae
    filter_upwards with y
    change (e t y).re = kernel t y
    change (Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * ↑(f y)).re =
      f y * Real.cos (2 * Real.pi * y * t)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [show -2 * Real.pi * y * t = -(2 * Real.pi * y * t) by ring, Real.cos_neg, mul_comm]
  have hIm (t : ℝ) : (𝓕 F t).im = 0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    change Complex.imCLM (∫ y, e t y) = 0
    rw [← Complex.imCLM.integral_comp_comm (hI t)]
    let j (y : ℝ) := (e t y).im
    change (∫ y, j y) = 0
    have hodd (y : ℝ) : j (-y) = -j y := by
      have hy : -2 * Real.pi * -y * t = -(-2 * Real.pi * y * t) := by ring
      change (Complex.exp (↑(-2 * Real.pi * -y * t) * Complex.I) * ↑(f (-y))).im =
        -(Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * ↑(f y)).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.exp_ofReal_mul_I_im]
      have hfneg : f (-y) = f y := he y
      rw [hfneg, hy, Real.sin_neg, neg_mul]
    have heq := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding j
    change (∫ y, j (-y)) = ∫ y, j y at heq
    simp_rw [hodd, integral_neg] at heq
    linarith
  refine ⟨hIm, ?_⟩
  have hHe : Function.Even H := by
    intro t
    rw [hcos, hcos]
    apply integral_congr_ae
    filter_upwards with y
    simp [kernel]
  have hTotal : (∫ t, H t) = f 0 := by
    have hInv := hFc.fourierInv_fourier_eq hF (show ContinuousAt F 0 from
      Complex.continuous_ofReal.continuousAt.comp hcont.continuousAt)
    rw [Real.fourierInv_eq'] at hInv
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hInv
    have hi := congrArg Complex.re hInv
    change Complex.reCLM (∫ x, (𝓕 F) x) = _ at hi
    rw [← Complex.reCLM.integral_comp_comm hF] at hi
    exact hi
  have negSide (x : ℝ) : G (-x) = f 0 - G x := by
    have hu := integral_add_compl (s := Iic x) measurableSet_Iic hH
    rw [compl_Iic, hTotal] at hu
    have hr := integral_comp_neg_Iic (-x) H
    have hp (t : ℝ) : H (-t) = H t := hHe t
    simp only [hp, neg_neg] at hr
    change G (-x) = _ at hr
    change G x + (∫ t in Ioi x, H t) = f 0 at hu
    linarith
  have hG0 : G 0 = f 0 / 2 := by
    have := negSide 0
    simp only [neg_zero] at this
    linarith
  have hSin (x : ℝ) (hx : 0 ≤ x) : G x = f 0 / 2 + ∫ y, f y * sineKernel x y := by
    have hs : Iic (0 : ℝ) ∪ Ioc 0 x = Iic x := Iic_union_Ioc_eq_Iic hx
    have hd : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) := by
      rw [Set.disjoint_left]
      exact fun t h₀ h₁ => (not_lt_of_ge h₀) h₁.1
    change (∫ t in Iic x, H t) = _
    rw [← hs, setIntegral_union hd measurableSet_Ioc hH.integrableOn hH.integrableOn]
    change G 0 + (∫ t in Ioc 0 x, H t) = _
    rw [hG0, ← intervalIntegral.integral_of_le hx]
    congr 1
    simp_rw [hcos]
    rw [intervalIntegral_integral_swap]
    · apply integral_congr_ae
      filter_upwards with y
      rw [intervalIntegral.integral_const_mul]
      congr 1
      by_cases hy : y = 0
      · simp [hy, sineKernel]
      · have hc : 2 * Real.pi * y ≠ 0 := mul_ne_zero (by positivity) hy
        rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
        simp [sineKernel, hy, div_eq_mul_inv, mul_comm]
    · let μ := volume.restrict (uIoc 0 x)
      have : IsFiniteMeasure μ := ⟨by simp [μ, uIoc_of_le hx]⟩
      have hI := (integrable_const (μ := μ) (1 : ℝ)).mul_prod hf.abs
      have hM : Continuous (fun p : ℝ × ℝ => kernel p.1 p.2) := by
        unfold kernel
        fun_prop
      apply hI.mono' hM.aestronglyMeasurable
      filter_upwards with p
      simp only [kernel, one_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  change (∀ x, 0 ≤ G x) ↔ _
  constructor
  · intro h x hx
    have hp := h x
    have hn := h (-x)
    rw [negSide, hSin x hx] at hn
    rw [hSin x hx] at hp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h x
    by_cases hx : 0 ≤ x
    · rw [hSin x hx]
      have hh := (abs_le.mp (h x hx)).1
      linarith
    · have hy : 0 ≤ -x := by linarith
      have hh := (abs_le.mp (h (-x) hy)).2
      have hr := negSide (-x)
      rw [neg_neg, hSin (-x) hy] at hr
      linarith

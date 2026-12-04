import OMAStatements.S_mo_364296

open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace

private theorem fourier_memLp_two {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 := by
  let F : Lp (α := ℝ) ℂ 2 := 𝓕 (hf₂.toLp f)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hae : 𝓕 f =ᵐ[volume] (F : ℝ → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      ((Lp.memLp F).locallyIntegrable (by norm_num))
    intro g hg hgc
    let φ : 𝓢(ℝ, ℂ) :=
      (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have htd := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ)
      (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f))
    change (𝓕 (Lp.toTemperedDistribution (hf₂.toLp f))) φ =
      Lp.toTemperedDistribution F φ at htd
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at htd
    change (∫ x, φ x • (𝓕 f) x) = ∫ x, φ x • F x
    calc
      (∫ x, φ x • (𝓕 f) x) = ∫ x, (𝓕 φ) x • f x := by
        rw [SchwartzMap.fourier_coe]
        have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
          apply LinearMap.ext
          intro x
          apply LinearMap.ext
          intro y
          change inner ℝ y x = inner ℝ x y
          exact real_inner_comm _ _
        have hsym := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
          (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          Real.continuous_fourierChar continuous_inner φ.integrable hf
        rw [hflip] at hsym
        exact hsym.symm
      _ = ∫ x, (𝓕 φ) x • (hf₂.toLp f) x := by
        apply integral_congr_ae
        filter_upwards [hf₂.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := htd
  exact (memLp_congr_ae hae).2 (Lp.memLp F)

private theorem reciprocal_memLp_two :
    MemLp (fun x : ℝ => (1 + |x|)⁻¹) 2 := by
  have hc : Continuous (fun x : ℝ => (1 + |x|)⁻¹) :=
    (show Continuous (fun x : ℝ => 1 + |x|) from continuous_const.add continuous_abs).inv₀
      (fun x => ne_of_gt (by linarith [abs_nonneg x]))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  refine integrable_inv_one_add_sq.mono' (by fun_prop) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inv_pow]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_abs x, abs_nonneg x]

theorem OMA.solution : type_of% @OMA.S_mo_364296.main := by
  intro f hf₂ hcompact hdiff _
  have hf : Integrable f := hdiff.continuous.integrable_of_hasCompactSupport hcompact
  have hdc := hdiff.continuous_deriv_one
  have hd : Integrable (deriv f) := hdc.integrable_of_hasCompactSupport hcompact.deriv
  refine ⟨hd, ?_⟩
  have hF := fourier_memLp_two hf hf₂
  have hDF := fourier_memLp_two hd (hdc.memLp_of_hasCompactSupport hcompact.deriv)
  have hnorm (x : ℝ) :
      ‖(𝓕 (deriv f)) x‖ = (2 * Real.pi) * (|x| * ‖(𝓕 f) x‖) := by
    rw [Real.fourier_deriv hf (hdiff.differentiable (by norm_num)) hd]
    simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  have hw : MemLp (fun x : ℝ => (1 + |x|) * ‖(𝓕 f) x‖) 2 := by
    have hs := hF.norm.add (hDF.norm.const_mul ((2 * Real.pi)⁻¹))
    convert hs using 1
    funext x
    change (1 + |x|) * ‖(𝓕 f) x‖ = ‖(𝓕 f) x‖ + (2 * Real.pi)⁻¹ * ‖(𝓕 (deriv f)) x‖
    rw [hnorm, ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
    ring
  refine (integrable_norm_iff hF.aestronglyMeasurable).1 ?_
  convert reciprocal_memLp_two.integrable_mul hw using 1
  funext x
  change ‖(𝓕 f) x‖ = (1 + |x|)⁻¹ * ((1 + |x|) * ‖(𝓕 f) x‖)
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 1 + |x| ≠ 0), one_mul]

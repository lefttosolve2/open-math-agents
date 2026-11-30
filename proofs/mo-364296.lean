import OMAStatements.S_mo_364296

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap TemperedDistribution ContDiff

namespace C3Fourier

lemma memLp_fourier {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 h₂.toLp
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h₁)]
    exact (Real.Lp.fourierTransform _).continuous
  have hdist : (F : 𝓢'(ℝ, ℂ)) = 𝓕 (h₂.toLp : 𝓢'(ℝ, ℂ)) :=
    (Lp.fourier_toTemperedDistribution_eq _).symm
  have hae : (F : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    apply ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure ℝ))
      ((Lp.memLp F).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
    intro g hg hgC
    have hgC' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgC.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let G := hgC'.toSchwartzMap hg'
    calc
      (∫ x, g x • F x ∂(volume : Measure ℝ)) = (F : 𝓢'(ℝ, ℂ)) G := by
        simp [Lp.toTemperedDistribution_apply, G, Function.comp_def, ← Complex.real_smul]
      _ = ∫ x, (𝓕 G) x * (h₂.toLp : ℝ → ℂ) x ∂(volume : Measure ℝ) := by
        simp [hdist, Lp.toTemperedDistribution_apply, smul_eq_mul]
      _ = ∫ x, (𝓕 G) x * f x ∂(volume : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]
      _ = ∫ x, (G : ℝ → ℂ) x * (𝓕 f) x ∂(volume : Measure ℝ) := by
        have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner h₁ G.integrable
        simpa [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral, mul_comm, real_inner_comm,
          smul_eq_mul] using hswap.symm
      _ = ∫ x, g x • (𝓕 f) x ∂(volume : Measure ℝ) := by
        simp [G, Function.comp_def, Complex.real_smul]
    rfl
  exact (Lp.memLp F).ae_eq hae

lemma compact_memLp {f : ℝ → ℂ} (hf : Continuous f) (hK : HasCompactSupport f) :
    MemLp f 2 := by
  obtain ⟨x, hx⟩ := hf.norm.exists_forall_ge_of_hasCompactSupport hK.norm
  exact hK.memLp_of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hx)

end C3Fourier

theorem OMA.solution : type_of% @OMA.S_mo_364296.main := by
  intro f hf₂ hfK hf _
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfK
  have hfd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hdi : Integrable (deriv f) := hfd.integrable_of_hasCompactSupport hfK.deriv
  have hF := C3Fourier.memLp_fourier hfi hf₂
  refine ⟨hdi, ?_⟩
  have hD := C3Fourier.memLp_fourier hdi (C3Fourier.compact_memLp hfd hfK.deriv)
  let c : ℂ := 2 * ↑Real.pi
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  let w : ℝ → ℂ := fun x => (1 + x * Complex.I)⁻¹
  have hwcontinuous : Continuous w := by
    apply Continuous.inv₀ (by fun_prop)
    intro x hx
    have hz := congrArg Complex.re hx
    simp at hz
  have hw : MemLp w 2 := by
    apply (memLp_two_iff_integrable_sq_norm hwcontinuous.aestronglyMeasurable).mpr
    have heq : (fun x : ℝ => ‖w x‖ ^ 2) = fun x : ℝ => (1 + x ^ 2)⁻¹ := by
      funext x
      change ‖(1 + (x : ℂ) * Complex.I)⁻¹‖ ^ 2 = _
      rw [Complex.sq_norm, Complex.normSq_inv, normSq_apply]
      simp [pow_two]
    rw [heq]
    exact integrable_inv_one_add_sq
  have hsum : MemLp (𝓕 f + c⁻¹ • 𝓕 (deriv f)) 2 := hF.add (hD.const_smul _)
  suffices heq : w * (𝓕 f + c⁻¹ • 𝓕 (deriv f)) = 𝓕 f by
    rw [← heq]
    exact hw.integrable_mul hsum
  funext x
  have hFourier := congrFun (Real.fourier_deriv hfi (hf.differentiable (by norm_num)) hdi) x
  have hx : 1 + (x : ℂ) * Complex.I ≠ 0 := by
    intro hh
    have hz := congrArg Complex.re hh
    simp at hz
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w] at *
  rw [hFourier]
  have hfactor : c⁻¹ * ((2 * ↑Real.pi * Complex.I * ↑x) * (𝓕 f) x) =
      (x * Complex.I) * (𝓕 f) x := by
    change c⁻¹ * ((c * Complex.I * ↑x) * (𝓕 f) x) = _
    field_simp
  rw [hfactor, ← one_add_mul, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

import OMAStatements.S_mo_326935

namespace OMA.P_mo_326935

open MeasureTheory SchwartzMap
open scoped FourierTransform LineDeriv ContDiff

abbrev V := EuclideanSpace ℝ (Fin 1)

noncomputable def e0 : V := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

lemma inner_e0_e0 : inner ℝ e0 e0 = 1 := by
  simp [e0]

noncomputable def uFn : V → ℂ := fun x => (inner ℝ x e0 : ℂ)

lemma measurable_uFn : Measurable uFn :=
  Complex.continuous_ofReal.measurable.comp
    ((continuous_id.inner continuous_const).measurable)

lemma hasTemperateGrowth_uFn : uFn.HasTemperateGrowth :=
  (Complex.ofRealCLM.comp ((innerSL ℝ).flip e0)).hasTemperateGrowth

noncomputable def T0 : 𝓢'(V, ℂ) :=
  hasTemperateGrowth_uFn.toTemperedDistribution volume

lemma T0_rep (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x => uFn x * ψ x) ∧ T0 ψ = ∫ x, uFn x * ψ x := by
  constructor
  · have h := (SchwartzMap.smulLeftCLM ℂ uFn ψ).integrable (μ := volume)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_uFn]
    exact smul_eq_mul _ _
  · rw [T0]
    change ∫ x, ψ x • uFn x = ∫ x, uFn x * ψ x
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact mul_comm _ _

lemma fourierInv_apply_zero (g : 𝓢(V, ℂ)) : (𝓕⁻ g) 0 = ∫ x, g x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp

lemma lineDeriv_zero_eq (φ : 𝓢(V, ℂ)) :
    (∂_{e0} φ) 0 = (2 * (Real.pi : ℂ) * Complex.I) * (𝓕 T0 φ) := by
  have h1 : 𝓕 (∂_{e0} φ) =
      (2 * (Real.pi : ℂ) * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · e0) (𝓕 φ) :=
    SchwartzMap.fourier_lineDerivOp_eq φ e0
  have h2 : (∂_{e0} φ) 0 = (𝓕⁻ (𝓕 (∂_{e0} φ))) 0 := by
    rw [FourierPair.fourierInv_fourier_eq]
  rw [h2, h1, fourierInv_apply_zero]
  have h3 : (𝓕 T0) φ = ∫ x, uFn x * (𝓕 φ) x := by
    rw [TemperedDistribution.fourier_apply]
    exact (T0_rep (𝓕 φ)).2
  rw [h3, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have htg : (inner ℝ · e0).HasTemperateGrowth := ((innerSL ℝ).flip e0).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
    Complex.real_smul, uFn]

noncomputable def bump : ContDiffBump (0 : V) := ⟨1, 2, zero_lt_one, by norm_num⟩

noncomputable def testFun (k : ℝ) (p : V) : ℂ :=
  (bump p : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (inner ℝ p e0 : ℂ))

lemma hasCompactSupport_testFun (k : ℝ) : HasCompactSupport (testFun k) := by
  have h1 : HasCompactSupport (fun p : V => (bump p : ℂ)) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  exact h1.mul_right

lemma contDiff_testFun (k : ℝ) : ContDiff ℝ ∞ (testFun k) := by
  have h1 : ContDiff ℝ ∞ (fun p : V => (bump p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  have h2 : ContDiff ℝ ∞ (fun p : V => Complex.I * (k : ℂ) * (inner ℝ p e0 : ℂ)) := by
    have hlin : ContDiff ℝ ∞ (fun p : V => (inner ℝ p e0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((innerSL ℝ).flip e0).contDiff
    exact contDiff_const.mul hlin
  exact h1.mul (Complex.contDiff_exp.comp h2)

noncomputable def testSchwartz (k : ℝ) : 𝓢(V, ℂ) :=
  (hasCompactSupport_testFun k).toSchwartzMap (contDiff_testFun k)

lemma norm_testSchwartz_le_one (k : ℝ) (p : V) : ‖testSchwartz k p‖ ≤ 1 := by
  change ‖(bump p : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (inner ℝ p e0 : ℂ))‖ ≤ 1
  rw [norm_mul]
  have harg : Complex.I * (k : ℂ) * (inner ℝ p e0 : ℂ) = ((k * inner ℝ p e0 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bump.nonneg' p)]
  exact bump.le_one

lemma lineDeriv_testSchwartz_zero (k : ℝ) :
    (∂_{e0} (testSchwartz k)) 0 = Complex.I * (k : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfd : HasFDerivAt (testSchwartz k) (fderiv ℝ (testSchwartz k) 0) ((0 : ℝ) • e0) := by
    simpa only [zero_smul] using (testSchwartz k).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • e0) e0 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
  have hcomp : HasDerivAt (fun t : ℝ => testSchwartz k (t • e0))
      ((fderiv ℝ (testSchwartz k) 0) e0) 0 :=
    hfd.comp_hasDerivAt 0 hline
  have hev : (fun t : ℝ => testSchwartz k (t • e0)) =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) := by
    have hcont : Continuous (fun t : ℝ => t • e0) := continuous_id.smul continuous_const
    have h0 : (0 : ℝ) • e0 = (0 : V) := zero_smul ℝ e0
    have hb : (fun t : ℝ => bump (t • e0)) =ᶠ[nhds (0 : ℝ)] (fun _ => (1 : ℝ)) := by
      have h1 := bump.eventuallyEq_one
      have h2 := hcont.continuousAt.tendsto (x := (0 : ℝ))
      rw [h0] at h2
      exact h2.eventually h1
    filter_upwards [hb] with t ht
    change (bump (t • e0) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (inner ℝ (t • e0) e0 : ℂ)) = _
    rw [ht, Complex.ofReal_one, one_mul, real_inner_smul_left, inner_e0_e0, mul_one]
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.I * (k : ℂ)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ))
        (Complex.I * (k : ℂ)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * (k : ℂ))
    simpa using hinner.cexp
  exact hcomp.unique (hexp.congr_of_eventuallyEq hev)

end OMA.P_mo_326935

open scoped FourierTransform in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326935.main) := by
  intro hmain
  obtain ⟨μ₁, μ₂, μ₃, μ₄, hμ₁, hμ₂, hμ₃, hμ₄, hrep⟩ :=
    hmain 1 zero_lt_one OMA.P_mo_326935.T0 OMA.P_mo_326935.uFn
      OMA.P_mo_326935.measurable_uFn OMA.P_mo_326935.T0_rep
  let M : ℝ := μ₁.real Set.univ + μ₂.real Set.univ + μ₃.real Set.univ + μ₄.real Set.univ
  have hM_nn : 0 ≤ M := by positivity
  let k : ℝ := 2 * Real.pi * (M + 1)
  let φ := OMA.P_mo_326935.testSchwartz k
  have hnorm_φ : ∀ p, ‖φ p‖ ≤ 1 := OMA.P_mo_326935.norm_testSchwartz_le_one k
  have hbd : ∀ (μ : MeasureTheory.Measure OMA.P_mo_326935.V) [MeasureTheory.IsFiniteMeasure μ],
      ‖∫ p, φ p ∂μ‖ ≤ μ.real Set.univ := by
    intro μ _
    simpa using MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hnorm_φ)
  have hle : ‖(𝓕 OMA.P_mo_326935.T0) φ‖ ≤ M := by
    rw [hrep φ]
    have h1 := hbd μ₁
    have h2 := hbd μ₂
    have h3 := hbd μ₃
    have h4 := hbd μ₄
    calc
      ‖(∫ p, φ p ∂μ₁) - (∫ p, φ p ∂μ₂) + Complex.I * ((∫ p, φ p ∂μ₃) - (∫ p, φ p ∂μ₄))‖
        ≤ ‖(∫ p, φ p ∂μ₁) - (∫ p, φ p ∂μ₂)‖ + ‖Complex.I * ((∫ p, φ p ∂μ₃) - (∫ p, φ p ∂μ₄))‖ :=
          norm_add_le _ _
      _ ≤ (‖∫ p, φ p ∂μ₁‖ + ‖∫ p, φ p ∂μ₂‖) + (‖∫ p, φ p ∂μ₃‖ + ‖∫ p, φ p ∂μ₄‖) := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ M := by linarith
  have heq := OMA.P_mo_326935.lineDeriv_zero_eq φ
  rw [OMA.P_mo_326935.lineDeriv_testSchwartz_zero k] at heq
  have hnorm_eq :
      ‖Complex.I * (k : ℂ)‖ = ‖(2 * (Real.pi : ℂ) * Complex.I) * (𝓕 OMA.P_mo_326935.T0 φ)‖ :=
    congr_arg norm heq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_pos : 0 < k := by positivity
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [norm_mul, Complex.norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
    h2, abs_of_pos hpi, abs_of_pos hk_pos] at hnorm_eq
  nlinarith

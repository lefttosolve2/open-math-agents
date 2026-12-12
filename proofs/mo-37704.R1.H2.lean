import OMAReductions.R_mo_37704_R1

open MeasureTheory Set
open OMA.S_mo_37704 (sphereParam sphereChart sphereMeasure SmoothOnSphere pZ)

namespace OMA.P_mo_37704_R1_H2

private lemma measurableSet_sphereChart : MeasurableSet sphereChart :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma sphereParam_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => sphereParam p.1 p.2) := by
  unfold sphereParam
  exact ((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)).prodMk
      (Real.contDiff_cos.comp contDiff_fst))

private lemma ae_mem_sphereChart_sphereMeasure :
    ∀ᵐ p ∂sphereMeasure, p ∈ sphereChart := by
  have h1 : ∀ᵐ p ∂volume.restrict sphereChart, p ∈ sphereChart :=
    ae_restrict_mem measurableSet_sphereChart
  exact withDensity_absolutelyContinuous _ _ h1

private lemma isFiniteMeasure_sphereMeasure : IsFiniteMeasure sphereMeasure := by
  constructor
  rw [sphereMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    ∫⁻ p in sphereChart, ENNReal.ofReal (Real.sin p.1)
      ≤ ∫⁻ _ in sphereChart, (1 : ENNReal) := by
        refine setLIntegral_mono' measurableSet_sphereChart (fun p _ => ?_)
        exact ENNReal.ofReal_le_one.mpr (Real.sin_le_one p.1)
    _ = volume sphereChart := by simp
    _ < ⊤ := by
        rw [sphereChart, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma deriv_eq_of_eqOn_sphereChart {f f' : ℝ × ℝ → ℂ}
    (h : ∀ p ∈ sphereChart, f p = f' p) {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    deriv (fun t => f (t, p.2)) p.1 = deriv (fun t => f' (t, p.2)) p.1 := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hp.1] with t ht
  exact h (t, p.2) ⟨ht, hp.2⟩

private lemma pZ_eq_of_eqOn_sphereChart {ħ r : ℝ} {f f' : ℝ × ℝ → ℂ}
    (h : ∀ p ∈ sphereChart, f p = f' p) {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    pZ ħ r f p = pZ ħ r f' p := by
  unfold pZ
  rw [h p hp, deriv_eq_of_eqOn_sphereChart h hp]

private lemma hasDerivAt_fst_of_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    HasDerivAt (fun t => f (t, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  have hdiff : DifferentiableAt ℝ f p := (hf.differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 := by
    simpa using (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hdiff.hasFDerivAt.comp_hasDerivAt p.1 h1

private lemma deriv_fst_eq_fderiv {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    deriv (fun t => f (t, p.2)) p.1 = fderiv ℝ f p (1, 0) :=
  (hasDerivAt_fst_of_contDiff hf p).deriv

private lemma continuous_pZ_of_contDiff (ħ r : ℝ) {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (pZ ħ r f) := by
  have hderiv : Continuous (fun p : ℝ × ℝ => deriv (fun t => f (t, p.2)) p.1) := by
    simp_rw [deriv_fst_eq_fderiv hf]
    exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  unfold pZ
  exact continuous_const.mul
    (((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).mul hderiv).add
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
        hf.continuous))

private lemma exists_bound_on_sphereChart {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    ∃ C : ℝ, ∀ p ∈ sphereChart, ‖g p‖ ≤ C := by
  have hK : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun p hp => hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩⟩

private lemma memLp_of_continuous {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 sphereMeasure := by
  have : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  obtain ⟨C, hC⟩ := exists_bound_on_sphereChart hg
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_mem_sphereChart_sphereMeasure.mono fun p hp => hC p hp)

private lemma memLp_pZ_of_smooth (ħ r : ℝ) {f : ℝ × ℝ → ℂ} (hf : SmoothOnSphere f) :
    MemLp (pZ ħ r f) 2 sphereMeasure := by
  obtain ⟨F, hF, hfeq⟩ := hf
  let f' : ℝ × ℝ → ℂ := fun p => F (sphereParam p.1 p.2)
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f' := hF.comp sphereParam_contDiff
  have hmem : MemLp (pZ ħ r f') 2 sphereMeasure :=
    memLp_of_continuous (continuous_pZ_of_contDiff ħ r hf')
  exact hmem.ae_eq (ae_mem_sphereChart_sphereMeasure.mono fun p hp =>
    (pZ_eq_of_eqOn_sphereChart hfeq hp).symm)

private lemma integrable_of_continuous_sphereMeasure {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    Integrable g sphereMeasure := by
  have : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  exact (memLp_of_continuous hg).integrable one_le_two

private lemma hasDerivAt_conj_mul_sin_sq (ħ r : ℝ) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ θ : ℝ) :
    HasDerivAt
      (fun t => (Complex.I * ħ / r) *
        (starRingEnd ℂ (f (t, φ)) * g (t, φ) * ((Real.sin t : ℝ) : ℂ) ^ 2))
      (((Real.sin θ : ℝ) : ℂ) *
        (starRingEnd ℂ (f (θ, φ)) * pZ ħ r g (θ, φ) -
          starRingEnd ℂ (pZ ħ r f (θ, φ)) * g (θ, φ))) θ := by
  have hf1 : HasDerivAt (fun t => f (t, φ)) (deriv (fun t => f (t, φ)) θ) θ := by
    rw [deriv_fst_eq_fderiv hf (θ, φ)]
    exact hasDerivAt_fst_of_contDiff hf (θ, φ)
  have hf_conj : HasDerivAt (fun t => starRingEnd ℂ (f (t, φ)))
      (starRingEnd ℂ (deriv (fun t => f (t, φ)) θ)) θ :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hf1
  have hg1 : HasDerivAt (fun t => g (t, φ)) (deriv (fun t => g (t, φ)) θ) θ := by
    rw [deriv_fst_eq_fderiv hg (θ, φ)]
    exact hasDerivAt_fst_of_contDiff hg (θ, φ)
  have hsin : HasDerivAt (fun t => ((Real.sin t : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
  have hsin2 := hsin.pow 2
  have hprod := ((hf_conj.mul hg1).mul hsin2).const_mul (Complex.I * ħ / r)
  have hval : (Complex.I * ħ / r) *
      ((starRingEnd ℂ (deriv (fun t => f (t, φ)) θ) * g (θ, φ) +
          starRingEnd ℂ (f (θ, φ)) * deriv (fun t => g (t, φ)) θ) *
        ((Real.sin θ : ℝ) : ℂ) ^ 2 +
        starRingEnd ℂ (f (θ, φ)) * g (θ, φ) *
          (2 * ((Real.sin θ : ℝ) : ℂ) ^ (2 - 1) * ((Real.cos θ : ℝ) : ℂ))) =
      ((Real.sin θ : ℝ) : ℂ) *
        (starRingEnd ℂ (f (θ, φ)) * pZ ħ r g (θ, φ) -
          starRingEnd ℂ (pZ ħ r f (θ, φ)) * g (θ, φ)) := by
    unfold pZ
    simp only [map_mul, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [← hval]
  exact hprod

private lemma inner_integral_eq_zero (ħ r : ℝ) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : ℝ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi,
      ((Real.sin θ : ℝ) : ℂ) *
        (starRingEnd ℂ (f (θ, φ)) * pZ ħ r g (θ, φ) -
          starRingEnd ℂ (pZ ħ r f (θ, φ)) * g (θ, φ)) = 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcont : Continuous (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) *
      (starRingEnd ℂ (f (θ, φ)) * pZ ħ r g (θ, φ) -
        starRingEnd ℂ (pZ ħ r f (θ, φ)) * g (θ, φ))) := by
    have hpair : Continuous (fun θ : ℝ => (θ, φ)) := continuous_id.prodMk continuous_const
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul
      (((Complex.continuous_conj.comp (hf.continuous.comp hpair)).mul
          ((continuous_pZ_of_contDiff ħ r hg).comp hpair)).sub
        ((Complex.continuous_conj.comp ((continuous_pZ_of_contDiff ħ r hf).comp hpair)).mul
          (hg.continuous.comp hpair)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_conj_mul_sin_sq ħ r hf hg φ θ)
    (hcont.intervalIntegrable 0 Real.pi)]
  simp [Real.sin_pi, Real.sin_zero]

private lemma pZ_symm_of_contDiff (ħ r : ℝ) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    (∫ p, starRingEnd ℂ (f p) * pZ ħ r g p ∂sphereMeasure) =
      ∫ p, starRingEnd ℂ (pZ ħ r f p) * g p ∂sphereMeasure := by
  have hcont1 : Continuous (fun p => starRingEnd ℂ (f p) * pZ ħ r g p) :=
    (Complex.continuous_conj.comp hf.continuous).mul (continuous_pZ_of_contDiff ħ r hg)
  have hcont2 : Continuous (fun p => starRingEnd ℂ (pZ ħ r f p) * g p) :=
    (Complex.continuous_conj.comp (continuous_pZ_of_contDiff ħ r hf)).mul hg.continuous
  apply sub_eq_zero.mp
  rw [← integral_sub (integrable_of_continuous_sphereMeasure hcont1)
    (integrable_of_continuous_sphereMeasure hcont2)]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.1)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).measurable
  rw [sphereMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∫ p in sphereChart,
      (ENNReal.ofReal (Real.sin p.1)).toReal •
        (starRingEnd ℂ (f p) * pZ ħ r g p - starRingEnd ℂ (pZ ħ r f p) * g p) =
      ∫ p in sphereChart, ((Real.sin p.1 : ℝ) : ℂ) *
        (starRingEnd ℂ (f p) * pZ ħ r g p - starRingEnd ℂ (pZ ħ r f p) * g p) := by
    refine setIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
    have hsin : 0 ≤ Real.sin p.1 :=
      Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1.le hp.1.2.le
    rw [ENNReal.toReal_ofReal hsin, Complex.real_smul]
  rw [hcongr]
  have hcont_full : Continuous (fun p : ℝ × ℝ => ((Real.sin p.1 : ℝ) : ℂ) *
      (starRingEnd ℂ (f p) * pZ ħ r g p - starRingEnd ℂ (pZ ħ r f p) * g p)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).mul
      (hcont1.sub hcont2)
  have hint : Integrable (fun p : ℝ × ℝ => ((Real.sin p.1 : ℝ) : ℂ) *
      (starRingEnd ℂ (f p) * pZ ħ r g p - starRingEnd ℂ (pZ ħ r f p) * g p))
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hK : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hcont_full.continuousOn.integrableOn_compact hK).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [sphereChart, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint]
  simp_rw [inner_integral_eq_zero ħ r hf hg]
  simp

private lemma pZ_symm_of_smooth (ħ r : ℝ) {f g : ℝ × ℝ → ℂ}
    (hf : SmoothOnSphere f) (hg : SmoothOnSphere g) :
    (∫ p, starRingEnd ℂ (f p) * pZ ħ r g p ∂sphereMeasure) =
      ∫ p, starRingEnd ℂ (pZ ħ r f p) * g p ∂sphereMeasure := by
  obtain ⟨F, hF, hfeq⟩ := hf
  obtain ⟨G, hG, hgeq⟩ := hg
  let f' : ℝ × ℝ → ℂ := fun p => F (sphereParam p.1 p.2)
  let g' : ℝ × ℝ → ℂ := fun p => G (sphereParam p.1 p.2)
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f' := hF.comp sphereParam_contDiff
  have hg' : ContDiff ℝ (⊤ : ℕ∞) g' := hG.comp sphereParam_contDiff
  have h1 : (∫ p, starRingEnd ℂ (f p) * pZ ħ r g p ∂sphereMeasure) =
      ∫ p, starRingEnd ℂ (f' p) * pZ ħ r g' p ∂sphereMeasure := by
    refine integral_congr_ae (ae_mem_sphereChart_sphereMeasure.mono fun p hp => ?_)
    dsimp only
    rw [hfeq p hp, pZ_eq_of_eqOn_sphereChart hgeq hp]
  have h2 : (∫ p, starRingEnd ℂ (pZ ħ r f p) * g p ∂sphereMeasure) =
      ∫ p, starRingEnd ℂ (pZ ħ r f' p) * g' p ∂sphereMeasure := by
    refine integral_congr_ae (ae_mem_sphereChart_sphereMeasure.mono fun p hp => ?_)
    dsimp only
    rw [pZ_eq_of_eqOn_sphereChart hfeq hp, hgeq p hp]
  rw [h1, h2]
  exact pZ_symm_of_contDiff ħ r hf' hg'

end OMA.P_mo_37704_R1_H2

theorem OMA.solution : OMA.R_mo_37704_R1.H2 := by
  intro ħ r _ _
  exact ⟨fun f hf _ => OMA.P_mo_37704_R1_H2.memLp_pZ_of_smooth ħ r hf,
    fun f g hf hg _ => OMA.P_mo_37704_R1_H2.pZ_symm_of_smooth ħ r hf hg⟩

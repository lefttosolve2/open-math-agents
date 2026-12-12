import OMAReductions.R_mo_37704_R1

open MeasureTheory Set
open OMA.S_mo_37704 (sphereParam sphereChart sphereMeasure SmoothOnSphere pX pY)

namespace OMA.P_mo_37704_R1_H3

private lemma measurableSet_sphereChart : MeasurableSet sphereChart :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma isFiniteMeasure_sphereMeasure : IsFiniteMeasure sphereMeasure := by
  constructor
  rw [sphereMeasure, withDensity_apply _ MeasurableSet.univ]
  have hle : (∫⁻ p in Set.univ, ENNReal.ofReal (Real.sin p.1) ∂volume.restrict sphereChart) ≤
      ∫⁻ _ in Set.univ, (1 : ENNReal) ∂volume.restrict sphereChart :=
    lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (Real.sin_le_one p.1)
  refine lt_of_le_of_lt hle ?_
  simp only [Measure.restrict_univ, lintegral_const, one_mul, Measure.restrict_apply_univ,
    sphereChart, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma ae_mem_sphereChart : ∀ᵐ p ∂sphereMeasure, p ∈ sphereChart := by
  rw [ae_iff]
  refine withDensity_absolutelyContinuous _ _ ?_
  have hset : {a : ℝ × ℝ | a ∉ sphereChart} ∩ sphereChart = ∅ := by ext p; simp
  rw [Measure.restrict_apply' measurableSet_sphereChart, hset, measure_empty]

private lemma ae_eq_sphereMeasure_of_eqOn {g q : ℝ × ℝ → ℂ}
    (heq : ∀ p ∈ sphereChart, g p = q p) : g =ᵐ[sphereMeasure] q := by
  filter_upwards [ae_mem_sphereChart] with p hp using heq p hp

private lemma memLp_sphereMeasure_of_continuous {g q : ℝ × ℝ → ℂ}
    (hq : Continuous q) (heq : ∀ p ∈ sphereChart, g p = q p) :
    MemLp g 2 sphereMeasure := by
  have : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  have hcomp : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hq.continuousOn
  have hqLp : MemLp q 2 sphereMeasure :=
    MemLp.of_bound hq.aestronglyMeasurable C <| by
      filter_upwards [ae_mem_sphereChart] with p hp
      exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  exact hqLp.ae_eq (ae_eq_sphereMeasure_of_eqOn heq).symm

private lemma integrableOn_sphereChart_of_continuous {q : ℝ × ℝ → ℂ} (hq : Continuous q) :
    IntegrableOn q sphereChart volume :=
  (hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma integral_sphereMeasure_eq {g q : ℝ × ℝ → ℂ}
    (heq : ∀ p ∈ sphereChart, g p = q p) :
    ∫ p, g p ∂sphereMeasure =
      ∫ p in sphereChart, ((Real.sin p.1 : ℝ) : ℂ) * q p ∂volume := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.1)) :=
    (Real.continuous_sin.comp continuous_fst).measurable.ennreal_ofReal
  rw [integral_congr_ae (ae_eq_sphereMeasure_of_eqOn heq), sphereMeasure,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
  have hsin : 0 ≤ Real.sin p.1 :=
    Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩
  rw [ENNReal.toReal_ofReal hsin, Complex.real_smul]

private lemma setIntegral_sphereChart_eq_zero_of_hasDerivAt_fst {A dA : ℝ × ℝ → ℂ}
    (hdA : Continuous dA)
    (hderiv : ∀ θ φ, HasDerivAt (fun t => A (t, φ)) (dA (θ, φ)) θ)
    (hbdry : ∀ φ, A (Real.pi, φ) = A (0, φ)) :
    ∫ p in sphereChart, dA p ∂volume = 0 := by
  have hint : Integrable dA ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_sphereChart_of_continuous hdA
  rw [sphereChart, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  have hinner : ∀ φ : ℝ, (∫ θ in Ioo (0 : ℝ) Real.pi, dA (θ, φ)) = 0 := fun φ => by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ φ)
        ((hdA.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
      hbdry φ, sub_self]
  simp [hinner]

private lemma setIntegral_sphereChart_eq_zero_of_hasDerivAt_snd {B dB : ℝ × ℝ → ℂ}
    (hdB : Continuous dB)
    (hderiv : ∀ θ φ, HasDerivAt (fun s => B (θ, s)) (dB (θ, φ)) φ)
    (hbdry : ∀ θ, B (θ, Real.pi) = B (θ, -Real.pi)) :
    ∫ p in sphereChart, dB p ∂volume = 0 := by
  have hint : Integrable dB ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_sphereChart_of_continuous hdB
  rw [sphereChart, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
  have hinner : ∀ θ : ℝ, (∫ φ in Ioo (-Real.pi) Real.pi, dB (θ, φ)) = 0 := fun θ => by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv θ φ)
        ((hdB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),
      hbdry θ, sub_self]
  simp [hinner]

private noncomputable def fθ (F : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ F (sphereParam p.1 p.2)
    (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1)

private noncomputable def fφRed (F : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ F (sphereParam p.1 p.2) (-Real.sin p.2, Real.cos p.2, 0)

private lemma continuous_sphereParam : Continuous (fun p : ℝ × ℝ => sphereParam p.1 p.2) := by
  unfold sphereParam
  fun_prop

private lemma continuous_fθ {F : ℝ × ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (fθ F) := by
  have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  exact (hfd.comp continuous_sphereParam).clm_apply (by fun_prop)

private lemma continuous_fφRed {F : ℝ × ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (fφRed F) := by
  have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  exact (hfd.comp continuous_sphereParam).clm_apply (by fun_prop)

private lemma hasDerivAt_sphereParam_θ (θ φ : ℝ) :
    HasDerivAt (fun t => sphereParam t φ)
      (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ) θ := by
  unfold sphereParam
  exact ((Real.hasDerivAt_sin θ).mul_const (Real.cos φ)).prodMk
    (((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).prodMk (Real.hasDerivAt_cos θ))

private lemma hasDerivAt_sphereParam_φ (θ φ : ℝ) :
    HasDerivAt (fun s => sphereParam θ s)
      (Real.sin θ • (-Real.sin φ, Real.cos φ, (0 : ℝ))) φ := by
  unfold sphereParam
  have h1 : HasDerivAt (fun s => Real.sin θ * Real.cos s) (Real.sin θ * -Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  have h2 : HasDerivAt (fun s => Real.sin θ * Real.sin s) (Real.sin θ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  have h3 : HasDerivAt (fun _ : ℝ => Real.cos θ) (Real.sin θ * 0) φ := by
    simpa using hasDerivAt_const φ (Real.cos θ)
  exact h1.prodMk (h2.prodMk h3)

private lemma hasDerivAt_comp_θ {F : ℝ × ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (θ φ : ℝ) :
    HasDerivAt (fun t => F (sphereParam t φ)) (fθ F (θ, φ)) θ :=
  ((hF.differentiable (by simp) (sphereParam θ φ)).hasFDerivAt).comp_hasDerivAt θ
    (hasDerivAt_sphereParam_θ θ φ)

private lemma hasDerivAt_comp_φ {F : ℝ × ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (θ φ : ℝ) :
    HasDerivAt (fun s => F (sphereParam θ s))
      (((Real.sin θ : ℝ) : ℂ) * fφRed F (θ, φ)) φ := by
  have h := ((hF.differentiable (by simp) (sphereParam θ φ)).hasFDerivAt).comp_hasDerivAt φ
    (hasDerivAt_sphereParam_φ θ φ)
  rw [ContinuousLinearMap.map_smul, Complex.real_smul] at h
  exact h

private lemma deriv_fst_eq_fθ {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    deriv (fun t => f (t, p.2)) p.1 = fθ F p := by
  have heq : (fun t => f (t, p.2)) =ᶠ[nhds p.1] (fun t => F (sphereParam t p.2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun t ht => hf (t, p.2) ⟨ht, hp.2⟩
  rw [heq.deriv_eq, (hasDerivAt_comp_θ hF p.1 p.2).deriv]

private lemma deriv_snd_eq_sin_mul_fφRed {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    deriv (fun s => f (p.1, s)) p.2 = ((Real.sin p.1 : ℝ) : ℂ) * fφRed F p := by
  have heq : (fun s => f (p.1, s)) =ᶠ[nhds p.2] (fun s => F (sphereParam p.1 s)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.2) fun s hs => hf (p.1, s) ⟨hp.1, hs⟩
  rw [heq.deriv_eq, (hasDerivAt_comp_φ hF p.1 p.2).deriv]

private noncomputable def pXExt (ħ r : ℝ) (F : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -((Complex.I * ħ / r) *
    (((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) * fθ F p -
     ((Real.sin p.2 : ℝ) : ℂ) * fφRed F p -
     ((Real.sin p.1 * Real.cos p.2 : ℝ) : ℂ) * F (sphereParam p.1 p.2)))

private noncomputable def pYExt (ħ r : ℝ) (F : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -((Complex.I * ħ / r) *
    (((Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) * fθ F p +
     ((Real.cos p.2 : ℝ) : ℂ) * fφRed F p -
     ((Real.sin p.1 * Real.sin p.2 : ℝ) : ℂ) * F (sphereParam p.1 p.2)))

private lemma continuous_pXExt (ħ r : ℝ) {F : ℝ × ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (pXExt ħ r F) := by
  unfold pXExt
  exact (continuous_const.mul
    ((((Complex.continuous_ofReal.comp ((Real.continuous_cos.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_snd))).mul (continuous_fθ hF)).sub
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
        (continuous_fφRed hF))).sub
      ((Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_snd))).mul
        (hF.continuous.comp continuous_sphereParam)))).neg

private lemma continuous_pYExt (ħ r : ℝ) {F : ℝ × ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (pYExt ħ r F) := by
  unfold pYExt
  exact (continuous_const.mul
    ((((Complex.continuous_ofReal.comp ((Real.continuous_cos.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd))).mul (continuous_fθ hF)).add
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).mul
        (continuous_fφRed hF))).sub
      ((Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd))).mul
        (hF.continuous.comp continuous_sphereParam)))).neg

private lemma pX_eqOn_sphereChart (ħ r : ℝ) {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2)) :
    ∀ p ∈ sphereChart, pX ħ r f p = pXExt ħ r F p := by
  intro p hp
  have hsin : (Real.sin p.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2))
  simp only [pX, pXExt, hf p hp, deriv_fst_eq_fθ hF hf hp, deriv_snd_eq_sin_mul_fφRed hF hf hp]
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hsin]

private lemma pY_eqOn_sphereChart (ħ r : ℝ) {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2)) :
    ∀ p ∈ sphereChart, pY ħ r f p = pYExt ħ r F p := by
  intro p hp
  have hsin : (Real.sin p.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2))
  simp only [pY, pYExt, hf p hp, deriv_fst_eq_fθ hF hf hp, deriv_snd_eq_sin_mul_fφRed hF hf hp]
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hsin]

private lemma hasDerivAt_conj {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (h : HasDerivAt u u' x) :
    HasDerivAt (fun t => starRingEnd ℂ (u t)) (starRingEnd ℂ u') x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_pair_θ {F G : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (θ φ : ℝ) :
    HasDerivAt (fun t => starRingEnd ℂ (F (sphereParam t φ)) * G (sphereParam t φ))
      (starRingEnd ℂ (fθ F (θ, φ)) * G (sphereParam θ φ) +
       starRingEnd ℂ (F (sphereParam θ φ)) * fθ G (θ, φ)) θ :=
  (hasDerivAt_conj (hasDerivAt_comp_θ hF θ φ)).mul (hasDerivAt_comp_θ hG θ φ)

private lemma hasDerivAt_pair_φ {F G : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (θ φ : ℝ) :
    HasDerivAt (fun s => starRingEnd ℂ (F (sphereParam θ s)) * G (sphereParam θ s))
      (((Real.sin θ : ℝ) : ℂ) *
        (starRingEnd ℂ (fφRed F (θ, φ)) * G (sphereParam θ φ) +
         starRingEnd ℂ (F (sphereParam θ φ)) * fφRed G (θ, φ))) φ := by
  have h := (hasDerivAt_conj (hasDerivAt_comp_φ hF θ φ)).mul (hasDerivAt_comp_φ hG θ φ)
  refine h.congr_deriv ?_
  simp only [map_mul, Complex.conj_ofReal]
  ring

private lemma pX_symm (ħ r : ℝ) {f g : ℝ × ℝ → ℂ} {F G : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    (hg : ∀ p ∈ sphereChart, g p = G (sphereParam p.1 p.2)) :
    (∫ p, starRingEnd ℂ (f p) * pX ħ r g p ∂sphereMeasure) =
      ∫ p, starRingEnd ℂ (pX ħ r f p) * g p ∂sphereMeasure := by
  let h : ℝ × ℝ → ℂ := fun p => starRingEnd ℂ (F (sphereParam p.1 p.2)) * G (sphereParam p.1 p.2)
  have hFcont : Continuous (fun p : ℝ × ℝ => F (sphereParam p.1 p.2)) :=
    hF.continuous.comp continuous_sphereParam
  have hGcont : Continuous (fun p : ℝ × ℝ => G (sphereParam p.1 p.2)) :=
    hG.continuous.comp continuous_sphereParam
  have hcont : Continuous h := (Complex.continuous_conj.comp hFcont).mul hGcont
  have h1cont : Continuous (fun p : ℝ × ℝ => starRingEnd ℂ (F (sphereParam p.1 p.2)) * pXExt ħ r G p) :=
    (Complex.continuous_conj.comp hFcont).mul (continuous_pXExt ħ r hG)
  have h2cont : Continuous (fun p : ℝ × ℝ => starRingEnd ℂ (pXExt ħ r F p) * G (sphereParam p.1 p.2)) :=
    (Complex.continuous_conj.comp (continuous_pXExt ħ r hF)).mul hGcont
  have h1eq : ∀ p ∈ sphereChart,
      starRingEnd ℂ (f p) * pX ħ r g p = starRingEnd ℂ (F (sphereParam p.1 p.2)) * pXExt ħ r G p :=
    fun p hp => by rw [hf p hp, pX_eqOn_sphereChart ħ r hG hg p hp]
  have h2eq : ∀ p ∈ sphereChart,
      starRingEnd ℂ (pX ħ r f p) * g p = starRingEnd ℂ (pXExt ħ r F p) * G (sphereParam p.1 p.2) :=
    fun p hp => by rw [pX_eqOn_sphereChart ħ r hF hf p hp, hg p hp]
  rw [integral_sphereMeasure_eq h1eq, integral_sphereMeasure_eq h2eq]
  rw [← sub_eq_zero, ← integral_sub
    (integrableOn_sphereChart_of_continuous (by fun_prop))
    (integrableOn_sphereChart_of_continuous (by fun_prop))]
  let A : ℝ × ℝ → ℂ := fun p => ((Real.sin p.1 * Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) * h p
  let dA : ℝ × ℝ → ℂ := fun p =>
    (((Real.cos p.1 * Real.cos p.1 + Real.sin p.1 * -Real.sin p.1) * Real.cos p.2 : ℝ) : ℂ) * h p +
    ((Real.sin p.1 * Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) *
      (starRingEnd ℂ (fθ F p) * G (sphereParam p.1 p.2) +
       starRingEnd ℂ (F (sphereParam p.1 p.2)) * fθ G p)
  let B : ℝ × ℝ → ℂ := fun p => ((Real.sin p.2 : ℝ) : ℂ) * h p
  let dB : ℝ × ℝ → ℂ := fun p =>
    ((Real.cos p.2 : ℝ) : ℂ) * h p +
    ((Real.sin p.2 : ℝ) : ℂ) *
      (((Real.sin p.1 : ℝ) : ℂ) *
        (starRingEnd ℂ (fφRed F p) * G (sphereParam p.1 p.2) +
         starRingEnd ℂ (F (sphereParam p.1 p.2)) * fφRed G p))
  have hdA_cont : Continuous dA := by
    have hc1 : Continuous (fun p : ℝ × ℝ =>
        (((Real.cos p.1 * Real.cos p.1 + Real.sin p.1 * -Real.sin p.1) * Real.cos p.2 : ℝ) : ℂ)) := by
      fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        ((Real.sin p.1 * Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ)) := by
      fun_prop
    exact (hc1.mul hcont).add (hc2.mul
      (((Complex.continuous_conj.comp (continuous_fθ hF)).mul hGcont).add
       ((Complex.continuous_conj.comp hFcont).mul (continuous_fθ hG))))
  have hdB_cont : Continuous dB := by
    have hc1 : Continuous (fun p : ℝ × ℝ => ((Real.cos p.2 : ℝ) : ℂ)) := by fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ => ((Real.sin p.2 : ℝ) : ℂ)) := by fun_prop
    have hc3 : Continuous (fun p : ℝ × ℝ => ((Real.sin p.1 : ℝ) : ℂ)) := by fun_prop
    exact (hc1.mul hcont).add (hc2.mul (hc3.mul
      (((Complex.continuous_conj.comp (continuous_fφRed hF)).mul hGcont).add
       ((Complex.continuous_conj.comp hFcont).mul (continuous_fφRed hG)))))
  have hA_zero : (∫ p in sphereChart, dA p ∂volume) = 0 := by
    refine setIntegral_sphereChart_eq_zero_of_hasDerivAt_fst (A := A) hdA_cont
      (fun θ φ => ?_) (fun φ => ?_)
    · exact ((((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).mul_const (Real.cos φ)).ofReal_comp).mul
        (hasDerivAt_pair_θ hF hG θ φ)
    · simp [A]
  have hB_zero : (∫ p in sphereChart, dB p ∂volume) = 0 := by
    refine setIntegral_sphereChart_eq_zero_of_hasDerivAt_snd (B := B) hdB_cont
      (fun θ φ => ?_) (fun θ => ?_)
    · exact ((Real.hasDerivAt_sin φ).ofReal_comp).mul (hasDerivAt_pair_φ hF hG θ φ)
    · simp [B]
  have hpt : ∀ p : ℝ × ℝ,
      ((Real.sin p.1 : ℝ) : ℂ) * (starRingEnd ℂ (F (sphereParam p.1 p.2)) * pXExt ħ r G p) -
      ((Real.sin p.1 : ℝ) : ℂ) * (starRingEnd ℂ (pXExt ħ r F p) * G (sphereParam p.1 p.2)) =
      -(Complex.I * ħ / r) * (dA p - dB p) := fun p => by
    have hsc : Complex.sin (p.1 : ℂ) ^ 2 + Complex.cos (p.1 : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq _
    simp only [pXExt, dA, dB, h, map_neg, map_mul, map_sub, map_div₀, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast
    linear_combination
      (Complex.I * (ħ : ℂ) / (r : ℂ)) * Complex.cos (p.2 : ℂ) *
        starRingEnd ℂ (F (sphereParam p.1 p.2)) * G (sphereParam p.1 p.2) * hsc
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub
    (integrableOn_sphereChart_of_continuous hdA_cont)
    (integrableOn_sphereChart_of_continuous hdB_cont),
    hA_zero, hB_zero, sub_self, mul_zero]

private lemma pY_symm (ħ r : ℝ) {f g : ℝ × ℝ → ℂ} {F G : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    (hg : ∀ p ∈ sphereChart, g p = G (sphereParam p.1 p.2)) :
    (∫ p, starRingEnd ℂ (f p) * pY ħ r g p ∂sphereMeasure) =
      ∫ p, starRingEnd ℂ (pY ħ r f p) * g p ∂sphereMeasure := by
  let h : ℝ × ℝ → ℂ := fun p => starRingEnd ℂ (F (sphereParam p.1 p.2)) * G (sphereParam p.1 p.2)
  have hFcont : Continuous (fun p : ℝ × ℝ => F (sphereParam p.1 p.2)) :=
    hF.continuous.comp continuous_sphereParam
  have hGcont : Continuous (fun p : ℝ × ℝ => G (sphereParam p.1 p.2)) :=
    hG.continuous.comp continuous_sphereParam
  have hcont : Continuous h := (Complex.continuous_conj.comp hFcont).mul hGcont
  have h1cont : Continuous (fun p : ℝ × ℝ => starRingEnd ℂ (F (sphereParam p.1 p.2)) * pYExt ħ r G p) :=
    (Complex.continuous_conj.comp hFcont).mul (continuous_pYExt ħ r hG)
  have h2cont : Continuous (fun p : ℝ × ℝ => starRingEnd ℂ (pYExt ħ r F p) * G (sphereParam p.1 p.2)) :=
    (Complex.continuous_conj.comp (continuous_pYExt ħ r hF)).mul hGcont
  have h1eq : ∀ p ∈ sphereChart,
      starRingEnd ℂ (f p) * pY ħ r g p = starRingEnd ℂ (F (sphereParam p.1 p.2)) * pYExt ħ r G p :=
    fun p hp => by rw [hf p hp, pY_eqOn_sphereChart ħ r hG hg p hp]
  have h2eq : ∀ p ∈ sphereChart,
      starRingEnd ℂ (pY ħ r f p) * g p = starRingEnd ℂ (pYExt ħ r F p) * G (sphereParam p.1 p.2) :=
    fun p hp => by rw [pY_eqOn_sphereChart ħ r hF hf p hp, hg p hp]
  rw [integral_sphereMeasure_eq h1eq, integral_sphereMeasure_eq h2eq]
  rw [← sub_eq_zero, ← integral_sub
    (integrableOn_sphereChart_of_continuous (by fun_prop))
    (integrableOn_sphereChart_of_continuous (by fun_prop))]
  let A : ℝ × ℝ → ℂ := fun p => ((Real.sin p.1 * Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) * h p
  let dA : ℝ × ℝ → ℂ := fun p =>
    (((Real.cos p.1 * Real.cos p.1 + Real.sin p.1 * -Real.sin p.1) * Real.sin p.2 : ℝ) : ℂ) * h p +
    ((Real.sin p.1 * Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) *
      (starRingEnd ℂ (fθ F p) * G (sphereParam p.1 p.2) +
       starRingEnd ℂ (F (sphereParam p.1 p.2)) * fθ G p)
  let B : ℝ × ℝ → ℂ := fun p => ((Real.cos p.2 : ℝ) : ℂ) * h p
  let dB : ℝ × ℝ → ℂ := fun p =>
    ((-Real.sin p.2 : ℝ) : ℂ) * h p +
    ((Real.cos p.2 : ℝ) : ℂ) *
      (((Real.sin p.1 : ℝ) : ℂ) *
        (starRingEnd ℂ (fφRed F p) * G (sphereParam p.1 p.2) +
         starRingEnd ℂ (F (sphereParam p.1 p.2)) * fφRed G p))
  have hdA_cont : Continuous dA := by
    have hc1 : Continuous (fun p : ℝ × ℝ =>
        (((Real.cos p.1 * Real.cos p.1 + Real.sin p.1 * -Real.sin p.1) * Real.sin p.2 : ℝ) : ℂ)) := by
      fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        ((Real.sin p.1 * Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ)) := by
      fun_prop
    exact (hc1.mul hcont).add (hc2.mul
      (((Complex.continuous_conj.comp (continuous_fθ hF)).mul hGcont).add
       ((Complex.continuous_conj.comp hFcont).mul (continuous_fθ hG))))
  have hdB_cont : Continuous dB := by
    have hc1 : Continuous (fun p : ℝ × ℝ => ((-Real.sin p.2 : ℝ) : ℂ)) := by fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ => ((Real.cos p.2 : ℝ) : ℂ)) := by fun_prop
    have hc3 : Continuous (fun p : ℝ × ℝ => ((Real.sin p.1 : ℝ) : ℂ)) := by fun_prop
    exact (hc1.mul hcont).add (hc2.mul (hc3.mul
      (((Complex.continuous_conj.comp (continuous_fφRed hF)).mul hGcont).add
       ((Complex.continuous_conj.comp hFcont).mul (continuous_fφRed hG)))))
  have hA_zero : (∫ p in sphereChart, dA p ∂volume) = 0 := by
    refine setIntegral_sphereChart_eq_zero_of_hasDerivAt_fst (A := A) hdA_cont
      (fun θ φ => ?_) (fun φ => ?_)
    · exact ((((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).mul_const (Real.sin φ)).ofReal_comp).mul
        (hasDerivAt_pair_θ hF hG θ φ)
    · simp [A]
  have hB_zero : (∫ p in sphereChart, dB p ∂volume) = 0 := by
    refine setIntegral_sphereChart_eq_zero_of_hasDerivAt_snd (B := B) hdB_cont
      (fun θ φ => ?_) (fun θ => ?_)
    · exact ((Real.hasDerivAt_cos φ).ofReal_comp).mul (hasDerivAt_pair_φ hF hG θ φ)
    · simp [B, h, sphereParam]
  have hpt : ∀ p : ℝ × ℝ,
      ((Real.sin p.1 : ℝ) : ℂ) * (starRingEnd ℂ (F (sphereParam p.1 p.2)) * pYExt ħ r G p) -
      ((Real.sin p.1 : ℝ) : ℂ) * (starRingEnd ℂ (pYExt ħ r F p) * G (sphereParam p.1 p.2)) =
      -(Complex.I * ħ / r) * (dA p + dB p) := fun p => by
    have hsc : Complex.sin (p.1 : ℂ) ^ 2 + Complex.cos (p.1 : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq _
    simp only [pYExt, dA, dB, h, map_neg, map_mul, map_sub, map_add, map_div₀, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast
    linear_combination
      (Complex.I * (ħ : ℂ) / (r : ℂ)) * Complex.sin (p.2 : ℂ) *
        starRingEnd ℂ (F (sphereParam p.1 p.2)) * G (sphereParam p.1 p.2) * hsc
  simp_rw [hpt]
  rw [integral_const_mul, integral_add
    (integrableOn_sphereChart_of_continuous hdA_cont)
    (integrableOn_sphereChart_of_continuous hdB_cont),
    hA_zero, hB_zero, add_zero, mul_zero]

end OMA.P_mo_37704_R1_H3

theorem OMA.solution : OMA.R_mo_37704_R1.H3 := by
  intro ħ r _ _ P hP f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
  rcases hP with rfl | rfl
  · exact ⟨OMA.P_mo_37704_R1_H3.memLp_sphereMeasure_of_continuous
      (OMA.P_mo_37704_R1_H3.continuous_pXExt ħ r hF)
      (OMA.P_mo_37704_R1_H3.pX_eqOn_sphereChart ħ r hF hf),
      OMA.P_mo_37704_R1_H3.pX_symm ħ r hF hG hf hg⟩
  · exact ⟨OMA.P_mo_37704_R1_H3.memLp_sphereMeasure_of_continuous
      (OMA.P_mo_37704_R1_H3.continuous_pYExt ħ r hF)
      (OMA.P_mo_37704_R1_H3.pY_eqOn_sphereChart ħ r hF hf),
      OMA.P_mo_37704_R1_H3.pY_symm ħ r hF hG hf hg⟩

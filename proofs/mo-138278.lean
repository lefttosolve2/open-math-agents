import OMAStatements.S_mo_138278
import Mathlib

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff InnerProductSpace Topology

namespace LogEnergy

private noncomputable abbrev time : Measure ℝ := volume.restrict (Ioi 0)

private noncomputable def gauss (t : ℝ) (z : ℂ) : ℝ :=
  Real.exp (-t * ‖z‖ ^ 2)

private lemma gauss_integrable {t : ℝ} (ht : 0 < t) : Integrable (gauss t) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (t : ℂ)) (by simpa) 0 (0 : ℂ)).norm
  change Integrable (fun z : ℂ ↦ Real.exp (-t * ‖z‖ ^ 2))
  simpa [Complex.norm_exp, ← Complex.ofReal_pow, neg_mul]
    using h

private lemma gauss_integral {t : ℝ} (ht : 0 < t) :
    ∫ z : ℂ, gauss t z = Real.pi / t := by
  simpa [gauss, Complex.finrank_real_complex] using
    (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) ht)

private lemma inv_time_gauss {a : ℝ} (ha : 0 < a) :
    (∫ t, (t ^ 2)⁻¹ * Real.exp (-a / t) ∂time) = a⁻¹ := by
  have heq' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • Real.exp (-a * t ^ (-1 : ℝ)) =
      (t ^ 2)⁻¹ * Real.exp (-a / t) := by
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg ht', Real.rpow_neg_one,
      Real.rpow_two, div_eq_mul_inv]
    simp
  change (∫ t in Ioi (0 : ℝ), _) = _
  rw [← setIntegral_congr_fun measurableSet_Ioi heq',
    integral_comp_rpow_Ioi (fun x : ℝ ↦ Real.exp (-a * x)) (p := -1) (by norm_num),
    integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp [one_div]

private lemma exp_diff_bound {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    |Real.exp (-a * t) - Real.exp (-b * t)| ≤ (a + b) * t := by
  have bound (c : ℝ) (hc : 0 ≤ c) :
      0 ≤ 1 - Real.exp (-c * t) ∧ 1 - Real.exp (-c * t) ≤ c * t := by
    constructor
    · have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
      linarith
    · linarith [Real.add_one_le_exp (-c * t)]
  obtain ⟨ha₀, ha₁⟩ := bound a ha
  obtain ⟨hb₀, hb₁⟩ := bound b hb
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha ht, mul_nonneg hb ht]

/-- Subtracting the Gaussian at unit distance gives a convergent integral in the scale
parameter and leaves the energy unchanged for densities of total mass zero. -/
private noncomputable def centered (t s : ℝ) : ℝ :=
  t⁻¹ * (Real.exp (-s * t) - Real.exp (-t))

private lemma centered_small {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    ‖centered t s‖ ≤ s + 1 := by
  rw [centered, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t⁻¹),
    ← div_eq_inv_mul, div_le_iff₀ ht]
  simpa using exp_diff_bound hs zero_le_one ht.le

private lemma centered_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun t ↦ centered t s) time := by
  change IntegrableOn _ (Ioi (0 : ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  have hm : Measurable (fun t ↦ centered t s) := by unfold centered; fun_prop
  constructor
  · refine (integrableOn_const (C := s + 1) (hs := by simp)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact centered_small hs.le ht.1
  · refine (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 1).add
      (integrableOn_exp_neg_Ioi 1))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have h₀ : 0 ≤ t⁻¹ := by positivity
    have h₁ : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht'.le
    rw [centered, norm_mul, Real.norm_eq_abs t⁻¹, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
      ((norm_sub_le _ _).trans_eq (by simp [Real.norm_eq_abs, abs_of_pos, Real.exp_pos]))

private lemma centered_integral {s : ℝ} (hs : 0 < s) :
    (∫ t, centered t s ∂time) = Real.log (s⁻¹) := by
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-x)) := by fun_prop
  have hz : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hi : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ ↦ Real.exp (-x))
    (hc.locallyIntegrable.locallyIntegrableOn _) hs zero_lt_one hz hi
  simpa [centered, one_div, mul_neg, smul_eq_mul] using h (by
    simpa [centered, mul_neg, smul_eq_mul, IntegrableOn] using centered_integrable hs)

private noncomputable def weight (t : ℝ) (q : ℂ) : ℝ :=
  (Real.pi / t) * gauss (Real.pi ^ 2 / t) q

private lemma weight_integrable {t : ℝ} (ht : 0 < t) : Integrable (weight t) :=
  (gauss_integrable (by positivity : 0 < Real.pi ^ 2 / t)).const_mul _

private noncomputable def phase (q z : ℂ) : ℂ :=
  Real.fourierChar (-⟪z, q⟫_ℝ)

private lemma phase_norm (q z : ℂ) : ‖phase q z‖ = 1 := by
  exact Circle.norm_coe _

private lemma phase_sub (q z w : ℂ) :
    phase q (z - w) = phase q z * starRingEnd ℂ (phase q w) := by
  simp only [phase, inner_sub_left, neg_sub, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  congr 2
  ring

private lemma phase_measurable : Measurable (fun x : ℂ × ℂ ↦ phase x.1 x.2) := by
  unfold phase
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).measurable

private lemma weight_phase {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∫ q, (weight t q : ℂ) * phase q z) = (gauss t z : ℂ) := by
  let b : ℝ := Real.pi ^ 2 / t
  have hb : 0 < b := by dsimp [b]; positivity
  have h := fourier_gaussian_innerProductSpace (b := (b : ℂ))
    (by simpa using hb) z
  have h' : (∫ q : ℂ, phase q z * (gauss b q : ℂ)) =
      (Real.pi / b : ℝ) * (gauss t z : ℂ) := by
    rw [Real.fourier_eq] at h
    have hexp : -(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / (b : ℂ) =
        ((-t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      dsimp [b]
      simp only [Complex.ofReal_div, Complex.ofReal_pow]
      field_simp [Real.pi_ne_zero, ht.ne']
    rw [hexp, ← Complex.ofReal_exp] at h
    simpa [phase, gauss, real_inner_comm, Circle.smul_def, smul_eq_mul,
      Complex.finrank_real_complex] using h
  calc
    (∫ q, (weight t q : ℂ) * phase q z) =
        (Real.pi / t : ℝ) * ∫ q : ℂ, phase q z * (gauss b q : ℂ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      simp only [weight, Complex.ofReal_mul, b]
      ring
    _ = _ := by
      rw [h']
      push_cast
      dsimp [b]
      simp only [Complex.ofReal_div, Complex.ofReal_pow]
      field_simp [Real.pi_ne_zero, ht.ne']

private noncomputable def spectral (f : ℂ → ℝ) (q : ℂ) : ℝ :=
  ‖𝓕 (fun z : ℂ ↦ (f z : ℂ)) q‖ ^ 2

private lemma spectral_nonneg (f : ℂ → ℝ) (q : ℂ) : 0 ≤ spectral f q := by
  unfold spectral
  positivity

/-- Fourier inversion of the Gaussian turns its spatial energy into a weighted square. -/
private lemma gaussian_energy {f : ℂ → ℝ} (hf : Continuous f) (hi : Integrable f)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : ℂ × ℂ, f x.1 * f x.2 * gauss t (x.1 - x.2)
      ∂((volume : Measure ℂ).prod (volume : Measure ℂ))) =
      ∫ q : ℂ, weight t q * spectral f q := by
  let m := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let F : ℂ × ℂ → ℂ := fun z ↦ (f z.1 : ℂ) * (f z.2 : ℂ)
  have hc : Integrable (fun z : ℂ ↦ (f z : ℂ)) := by
    refine (integrable_norm_iff (Complex.continuous_ofReal.comp hf).aestronglyMeasurable).mp ?_
    simpa using hi.norm
  have hF : Integrable F m := hc.mul_prod hc
  let g : (ℂ × ℂ) × ℂ → ℂ :=
    fun z ↦ F z.1 * (weight t z.2 : ℂ) * phase z.2 (z.1.1 - z.1.2)
  have hw : Integrable (fun q : ℂ ↦ (weight t q : ℂ)) := by
    have hm : Continuous (weight t) := by unfold weight gauss; fun_prop
    refine (integrable_norm_iff (Complex.continuous_ofReal.comp hm).aestronglyMeasurable).mp ?_
    simpa using (weight_integrable ht).norm
  have hg : Integrable g (m.prod volume) := by
    refine (hF.mul_prod hw).mono ?_ ?_
    · have hp := phase_measurable.comp
        (show Measurable (fun z : (ℂ × ℂ) × ℂ ↦ (z.2, z.1.1 - z.1.2)) by fun_prop)
      exact ((hF.mul_prod hw).aestronglyMeasurable.mul hp.aestronglyMeasurable)
    · filter_upwards with z
      simp [g, phase_norm]
  have hphase (q : ℂ) :
      ∫ x : ℂ × ℂ, F x * phase q (x.1 - x.2) ∂m = (spectral f q : ℂ) := by
    let u : ℂ → ℂ := fun z ↦ phase q z * (f z : ℂ)
    have hu : Integrable u := by
      simpa [u, phase, Circle.smul_def, smul_eq_mul] using
        (Real.fourierIntegral_convergent_iff q).2 hc
    have hu' : ∫ z, u z = 𝓕 (fun z : ℂ ↦ (f z : ℂ)) q := by
      simp [u, phase, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    have hconj : (∫ z, starRingEnd ℂ (u z)) = starRingEnd ℂ (∫ z, u z) :=
      by
        simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
          (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hu)
    calc
      (∫ x : ℂ × ℂ, F x * phase q (x.1 - x.2) ∂m) =
          ∫ x : ℂ × ℂ, u x.1 * starRingEnd ℂ (u x.2) ∂m := by
        apply integral_congr_ae
        filter_upwards with x
        rw [phase_sub]
        simp only [u, F, map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by
        rw [show m = (volume : Measure ℂ).prod volume from rfl,
          integral_prod_mul u (fun z ↦ starRingEnd ℂ (u z)), hconj, hu',
          Complex.mul_conj, Complex.normSq_eq_norm_sq, spectral]
  apply Complex.ofReal_injective
  simp only [← integral_complex_ofReal, Complex.ofReal_mul]
  calc
    (∫ x : ℂ × ℂ, F x * (gauss t (x.1 - x.2) : ℂ) ∂m) =
        ∫ x : ℂ × ℂ, (∫ q : ℂ, g (x, q)) ∂m := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← weight_phase ht, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      simp only [g]
      ring
    _ = ∫ q : ℂ, ∫ x : ℂ × ℂ, g (x, q) ∂m := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      rw [← hphase, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [g]
      ring

private noncomputable abbrev planePair : Measure (ℂ × ℂ) :=
  (volume : Measure ℂ).prod (volume : Measure ℂ)

private noncomputable def spatial (f : ℂ → ℝ) (t : ℝ) (x : ℂ × ℂ) : ℝ :=
  (f x.1 * f x.2) * centered t (‖x.1 - x.2‖ ^ 2)

private lemma gauss_le_one {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : gauss t z ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

private lemma spatial_slice {f : ℂ → ℝ} (hf : Continuous f) (hi : Integrable f)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℂ × ℂ ↦ f x.1 * f x.2 * gauss t (x.1 - x.2)) planePair := by
  refine (hi.norm.mul_prod hi.norm).mono' (by unfold gauss; fun_prop) ?_
  filter_upwards with x
  simp only [norm_mul, gauss, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (gauss_le_one ht.le _)

private lemma centered_eq (t : ℝ) (x : ℂ) :
    centered t (‖x‖ ^ 2) = t⁻¹ * (gauss t x - Real.exp (-t)) := by
  unfold centered gauss
  rw [mul_comm (-(‖x‖ ^ 2)) t, mul_neg, ← neg_mul]

private lemma spatial_slice_centered {f : ℂ → ℝ} (hf : Continuous f) (hi : Integrable f)
    {t : ℝ} (ht : 0 < t) : Integrable (spatial f t) planePair := by
  have h := (spatial_slice hf hi ht).sub ((hi.mul_prod hi).mul_const (Real.exp (-t)))
  convert h.const_mul t⁻¹ using 1
  ext x
  simp only [Pi.sub_apply, spatial, centered_eq]
  ring

private lemma spatial_integrable {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hi : Integrable f) :
    Integrable (fun x : ℝ × (ℂ × ℂ) ↦ spatial f x.1 x.2) (time.prod planePair) := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  let D := ∫ z : ℂ, ‖f z‖
  have hm : Measurable (fun x : ℝ × (ℂ × ℂ) ↦ spatial f x.1 x.2) := by
    unfold spatial centered
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact spatial_slice_centered hf hi ht
  change IntegrableOn (fun t ↦ ∫ x : ℂ × ℂ, ‖spatial f t x‖ ∂planePair) (Ioi (0 : ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  have hsm : Measurable (fun t ↦ ∫ x : ℂ × ℂ, ‖spatial f t x‖ ∂planePair) :=
    (hm.norm.stronglyMeasurable.integral_prod_right' (ν := planePair)).measurable
  have hpair (c : ℝ) :
      (∫ x : ℂ × ℂ, (‖f x.1‖ * ‖f x.2‖) * c ∂planePair) = (D * D) * c := by
    rw [integral_mul_const, integral_prod_mul (fun z : ℂ ↦ ‖f z‖) (fun z : ℂ ↦ ‖f z‖)]
  constructor
  · -- On the support of the density, the centered kernel is uniformly bounded as the scale tends to zero.
    refine (integrableOn_const (C := (D * D) * ((2 * R) ^ 2 + 1)) (hs := by simp)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), ← hpair]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ norm_nonneg _))
      ((hi.norm.mul_prod hi.norm).mul_const _) ?_
    filter_upwards with x
    by_cases h₁ : f x.1 = 0
    · simp [spatial, h₁]
    by_cases h₂ : f x.2 = 0
    · simp [spatial, h₂]
    have h₁' : ‖x.1‖ ≤ R := by
      simpa using norm_le_of_mem_closedBall (hR (subset_tsupport f h₁))
    have h₂' : ‖x.2‖ ≤ R := by
      simpa using norm_le_of_mem_closedBall (hR (subset_tsupport f h₂))
    rw [spatial, norm_mul, norm_mul]
    gcongr
    exact (centered_small (sq_nonneg _) ht.1).trans (by
      have hh := norm_sub_le x.1 x.2
      nlinarith [mul_nonneg (norm_nonneg (x.1 - x.2)) (show 0 ≤ 2 * R - ‖x.1 - x.2‖ by linarith),
        mul_nonneg (show 0 ≤ 2 * R by linarith [norm_nonneg x.1])
          (show 0 ≤ 2 * R - ‖x.1 - x.2‖ by linarith)])
  · -- Integrating the planar Gaussian gives a factor of one inverse power of the scale.
    have hinv : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioi
      change t ^ (-2 : ℝ) = _
      rw [Real.rpow_neg (by linarith [mem_Ioi.mp ht]), Real.rpow_two]
    have hdom := (hinv.const_mul (D * C * Real.pi)).add
      ((integrableOn_exp_neg_Ioi 1).const_mul (D * D))
    refine hdom.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₁ : 1 < t := ht
    have ht₀ : 0 < t := by linarith
    have hb : 0 ≤ t⁻¹ := by positivity
    have hB (x : ℂ × ℂ) :
        ‖spatial f t x‖ ≤ t⁻¹ * (C * (‖f x.2‖ * gauss t (x.1 - x.2))) +
          (‖f x.1‖ * ‖f x.2‖) * Real.exp (-t) := by
      rw [spatial, centered_eq, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs t⁻¹,
        abs_of_nonneg hb]
      have h := norm_sub_le (gauss t (x.1 - x.2)) (Real.exp (-t))
      have hex : ‖Real.exp (-t)‖ = Real.exp (-t) := by simp [Real.norm_eq_abs]
      have hga : ‖gauss t (x.1 - x.2)‖ = gauss t (x.1 - x.2) := by
        simp [gauss, Real.norm_eq_abs]
      rw [hex, hga] at h
      have h₁ : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht₁.le
      calc
        _ ≤ (‖f x.1‖ * ‖f x.2‖) * (t⁻¹ * (gauss t (x.1 - x.2) + Real.exp (-t))) := by
          gcongr
        _ ≤ _ := by
          rw [mul_add, mul_add]
          apply add_le_add
          · calc
              _ = t⁻¹ * (‖f x.1‖ * (‖f x.2‖ * gauss t (x.1 - x.2))) := by ring
              _ ≤ _ := by
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hC _) (by unfold gauss; positivity)) hb
          · calc
              _ = (‖f x.1‖ * ‖f x.2‖) * Real.exp (-t) * t⁻¹ := by ring
              _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁
    have hg : Integrable (fun x : ℂ × ℂ ↦ ‖f x.2‖ * gauss t (x.1 - x.2)) planePair :=
      hi.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (gauss_integrable ht₀)
    have hgval : (∫ x : ℂ × ℂ, ‖f x.2‖ * gauss t (x.1 - x.2) ∂planePair) =
        D * (Real.pi / t) := by
      rw [integral_prod_symm _ hg]
      simp_rw [integral_const_mul, integral_sub_right_eq_self (gauss t), gauss_integral ht₀]
      rw [integral_mul_const]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    calc
      _ ≤ ∫ x : ℂ × ℂ, t⁻¹ * (C * (‖f x.2‖ * gauss t (x.1 - x.2))) +
            (‖f x.1‖ * ‖f x.2‖) * Real.exp (-t) ∂planePair :=
        integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ norm_nonneg _))
          ((hg.const_mul C |>.const_mul t⁻¹).add
            ((hi.norm.mul_prod hi.norm).mul_const _)) (Eventually.of_forall hB)
      _ = _ := by
        rw [integral_add (hg.const_mul C |>.const_mul t⁻¹)
          ((hi.norm.mul_prod hi.norm).mul_const _), integral_const_mul, integral_const_mul,
          hgval, hpair]
        change _ = (D * C * Real.pi) * (t ^ 2)⁻¹ + D * D * Real.exp (-t)
        field_simp [ht₀.ne']

private lemma spatial_logarithm {f : ℂ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hs : HasCompactSupport f) :
    (∫ t, (∫ x, spatial f t x ∂planePair) ∂time) =
      2 * ∫ z : ℂ, ∫ w : ℂ, f z * f w * Real.log (‖z - w‖⁻¹) := by
  let L : ℂ × ℂ → ℝ := fun x ↦ 2 * (f x.1 * f x.2 * Real.log (‖x.1 - x.2‖⁻¹))
  have hs' := spatial_integrable hf hs hi
  have hL : (fun x ↦ ∫ t, spatial f t x ∂time) =ᵐ[planePair] L := by
    have hne : ∀ᵐ x : ℂ × ℂ ∂planePair, x.1 ≠ x.2 := by
      refine (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2 ?_
      exact Eventually.of_forall (fun z ↦ (volume.ae_ne z).mono (fun _ hw ↦ Ne.symm hw))
    filter_upwards [hne] with x hx
    have hp : 0 < ‖x.1 - x.2‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _
    simp only [spatial, integral_const_mul, centered_integral hp, L, Real.log_inv, Real.log_pow]
    ring
  have hLi : Integrable L planePair := hs'.integral_prod_right.congr hL
  calc
    (∫ t, (∫ x, spatial f t x ∂planePair) ∂time) =
        ∫ x, (∫ t, spatial f t x ∂time) ∂planePair := integral_integral_swap hs'
    _ = ∫ x, L x ∂planePair := integral_congr_ae hL
    _ = _ := by
      rw [integral_prod L hLi]
      simp only [L, integral_const_mul]

private lemma spatial_zero_mass {f : ℂ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hmass : (∫ z, f z) = 0) {t : ℝ} (ht : 0 < t) :
    (∫ x, spatial f t x ∂planePair) =
      t⁻¹ * ∫ q : ℂ, weight t q * spectral f q := by
  let A : ℂ × ℂ → ℝ := fun x ↦ f x.1 * f x.2 * gauss t (x.1 - x.2)
  let B : ℂ × ℂ → ℝ := fun x ↦ f x.1 * f x.2 * Real.exp (-t)
  have heq : spatial f t = fun x ↦ t⁻¹ * (A x - B x) := by
    funext x
    simp only [spatial, centered_eq, A, B]
    ring
  have hB : (∫ x, B x ∂planePair) = 0 := by
    simp only [B, integral_mul_const, integral_prod_mul f f, hmass, zero_mul]
  rw [heq, integral_const_mul, integral_sub (spatial_slice hf hi ht)
    ((hi.mul_prod hi).mul_const _), hB, sub_zero, gaussian_energy hf hi ht]

private lemma spectral_measurable {f : ℂ → ℝ} (hf : Continuous f) : Measurable (spectral f) := by
  have hm : Measurable (fun x : ℂ × ℂ ↦ phase x.1 x.2 * (f x.2 : ℂ)) :=
    phase_measurable.mul (Complex.continuous_ofReal.comp (hf.comp continuous_snd)).measurable
  have h := (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  have heq : spectral f = fun q ↦ ‖∫ z, phase q z * (f z : ℂ)‖ ^ 2 := by
    funext q
    simp [spectral, Real.fourier_eq, phase, Circle.smul_def, smul_eq_mul]
  rw [heq]
  exact h.norm.pow_const _

private lemma spectral_le (f : ℂ → ℝ) (q : ℂ) :
    spectral f q ≤ (∫ z, ‖f z‖) ^ 2 := by
  have h : ‖𝓕 (fun z : ℂ ↦ (f z : ℂ)) q‖ ≤ ∫ z, ‖f z‖ := by
    rw [Real.fourier_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp [Circle.norm_smul])
  exact pow_le_pow_left₀ (norm_nonneg _) h _

private noncomputable def frequency (f : ℂ → ℝ) (t : ℝ) (q : ℂ) : ℝ :=
  t⁻¹ * (weight t q * spectral f q)

private lemma frequency_integrable {f : ℂ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hs : HasCompactSupport f) (hmass : (∫ z, f z) = 0) :
    Integrable (fun x : ℝ × ℂ ↦ frequency f x.1 x.2) (time.prod volume) := by
  have hm : Measurable (fun x : ℝ × ℂ ↦ frequency f x.1 x.2) := by
    unfold frequency
    exact (measurable_fst.inv).mul
      ((show Measurable (fun x : ℝ × ℂ ↦ weight x.1 x.2) by unfold weight gauss; fun_prop).mul
        ((spectral_measurable hf).comp measurable_snd))
  have hn (t : ℝ) (ht : 0 < t) (q : ℂ) : 0 ≤ frequency f t q := by
    unfold frequency weight gauss
    exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (spectral_nonneg f q))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    refine ((weight_integrable ht').mul_const (t⁻¹ * (∫ z, ‖f z‖) ^ 2)).mono'
      (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht' q), frequency, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (spectral_le f q) (by positivity))
      (show 0 ≤ weight t q by unfold weight gauss; positivity)
  · refine (spatial_integrable hf hs hi).integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    rw [spatial_zero_mass hf hi hmass ht]
    calc
      _ = ∫ q : ℂ, frequency f t q := (integral_const_mul _ _).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun q ↦
        (Real.norm_of_nonneg (hn t ht q)).symm))

private lemma frequency_integral {f : ℂ → ℝ} {q : ℂ} (hq : q ≠ 0) :
    (∫ t, frequency f t q ∂time) = Real.pi⁻¹ * (spectral f q / ‖q‖ ^ 2) := by
  let a := Real.pi ^ 2 * ‖q‖ ^ 2
  have ha : 0 < a := mul_pos (sq_pos_of_pos Real.pi_pos)
    (pow_pos (norm_pos_iff.mpr hq) _)
  have hex (t : ℝ) :
      frequency f t q = (Real.pi * spectral f q) * ((t ^ 2)⁻¹ * Real.exp (-a / t)) := by
    have harg : -(Real.pi ^ 2 / t) * ‖q‖ ^ 2 = -a / t := by
      dsimp [a]
      ring
    unfold frequency weight gauss
    rw [harg, ← inv_pow]
    ring
  simp_rw [hex]
  rw [integral_const_mul, inv_time_gauss ha]
  dsimp [a]
  field_simp [Real.pi_ne_zero, norm_ne_zero_iff.mpr hq]

/-- In dimension two the change to angular frequency contributes a quadratic Jacobian. -/
private lemma angular_scaling (f : ℂ → ℝ) :
    (2 * Real.pi) * (∫ p : ℂ, ‖OMA.S_mo_138278.fourierHat f p / p‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ q : ℂ, spectral f q / ‖q‖ ^ 2 := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℂ → ℝ := fun q ↦ spectral f q / ‖q‖ ^ 2
  have heq (p : ℂ) : ‖OMA.S_mo_138278.fourierHat f p / p‖ ^ 2 = (c ^ 4)⁻¹ * g (c⁻¹ • p) := by
    have harg : p / (2 * Real.pi : ℂ) = c⁻¹ • p := by
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      simp [c]
    rw [OMA.S_mo_138278.fourierHat, harg]
    have hc' : (2 * Real.pi : ℂ) = (c : ℂ) := by simp [c]
    rw [hc', norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    simp only [g, spectral, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    by_cases hp : p = 0
    · simp [hp]
    field_simp [hc.ne', norm_ne_zero_iff.mpr hp]
  change c * (∫ p : ℂ, _) = c⁻¹ * (∫ q, g q)
  simp_rw [heq]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℂ))
    g hc.le, Complex.finrank_real_complex, smul_eq_mul]
  field_simp [hc.ne']

end LogEnergy

theorem OMA.solution : type_of% @OMA.S_mo_138278.main := by
  intro f hdiff hs hmass
  have hf := hdiff.continuous
  have hi : Integrable f (volume : Measure ℂ) := hf.integrable_of_hasCompactSupport hs
  have hfreq := LogEnergy.frequency_integrable hf hi hs hmass
  have htEq : (fun t ↦ ∫ x, LogEnergy.spatial f t x ∂LogEnergy.planePair) =ᵐ[LogEnergy.time]
      (fun t ↦ ∫ q, LogEnergy.frequency f t q) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    rw [LogEnergy.spatial_zero_mass hf hi hmass ht]
    simp only [LogEnergy.frequency, integral_const_mul]
  have hqEq : (fun q ↦ ∫ t, LogEnergy.frequency f t q ∂LogEnergy.time) =ᵐ[(volume : Measure ℂ)]
      (fun q ↦ Real.pi⁻¹ * (LogEnergy.spectral f q / ‖q‖ ^ 2)) := by
    filter_upwards [volume.ae_ne (0 : ℂ)] with q hq
    exact LogEnergy.frequency_integral hq
  have h := (LogEnergy.spatial_logarithm hf hi hs).symm.trans
    ((integral_congr_ae htEq).trans ((integral_integral_swap hfreq).trans (integral_congr_ae hqEq)))
  rw [integral_const_mul] at h
  rw [LogEnergy.angular_scaling]
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [h]
  field_simp [Real.pi_ne_zero]

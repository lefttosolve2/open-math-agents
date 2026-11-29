import InfoTheory.Solutions.PoissonCapacityProof.GaussianFourier
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

private noncomputable def unitSegment : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

/-- Periodization on the real line in unit-circle coordinates. -/
noncomputable def periodizeUnit {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (u : ℝ) : E :=
  ∑' n : ℤ, f (u + n)

private theorem lintegral_periodize_enorm {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (hf : Integrable f) :
    (∫⁻ u, ∑' n : ℤ, ‖f (u + n)‖ₑ ∂unitSegment) = ∫⁻ x, ‖f x‖ₑ := by
  have hmeas (n : ℤ) : AEMeasurable (fun u : ℝ ↦ ‖f (u + n)‖ₑ) unitSegment := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
    exact hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      (h.mono_left Measure.restrict_le_self.absolutelyContinuous)
  rw [lintegral_tsum hmeas]
  let hdom := isAddFundamentalDomain_Ioc (by norm_num : 0 < (1 : ℝ)) 0 volume
  let e := AddSubgroup.zmultiplesEquivInt (by norm_num : (1 : ℝ) ≠ 0)
  rw [hdom.lintegral_eq_tsum'' (fun x ↦ ‖f x‖ₑ), ← e.symm.toEquiv.tsum_eq]
  simp only [unitSegment, zero_add]
  apply tsum_congr
  intro n
  apply lintegral_congr
  intro x
  change ‖f (x + (n : ℝ))‖ₑ = ‖f (((e.symm n : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) + x)‖ₑ
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_one, add_comm]

private theorem periodize_summable_ae {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℝ → E) (hf : Integrable f) :
    ∀ᵐ u ∂unitSegment, Summable (fun n : ℤ ↦ f (u + n)) := by
  have hmeas (n : ℤ) : AEMeasurable (fun u : ℝ ↦ ‖f (u + n)‖ₑ) unitSegment := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
    exact hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      (h.mono_left Measure.restrict_le_self.absolutelyContinuous)
  have hfin := (hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral).ne
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas)
    ((lintegral_periodize_enorm f hf).trans_ne hfin)
  filter_upwards [hae] with u hu
  apply Summable.of_norm
  exact NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp hu.ne)

private theorem volume_unit_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- Wrapping decreases the L¹ distance. The real-line densities are in unit coordinates. -/
theorem wrappedL1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g)
    {F G : UnitAddCircle → E} (hF : Integrable F AddCircle.haarAddCircle)
    (hG : Integrable G AddCircle.haarAddCircle)
    (hFw : ∀ u ∈ Ioc (0 : ℝ) 1, F (u : UnitAddCircle) = periodizeUnit f u)
    (hGw : ∀ u ∈ Ioc (0 : ℝ) 1, G (u : UnitAddCircle) = periodizeUnit g u) :
    (∫ u, ‖F u - G u‖ ∂AddCircle.haarAddCircle) ≤ ∫ x, ‖f x - g x‖ := by
  have hpoint : ∀ᵐ u : ℝ ∂unitSegment, ‖F (u : UnitAddCircle) - G (u : UnitAddCircle)‖ₑ ≤
      ∑' n : ℤ, ‖f (u + n) - g (u + n)‖ₑ := by
    filter_upwards [periodize_summable_ae f hf, periodize_summable_ae g hg,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu hv hmem
    rw [hFw u hmem, hGw u hmem, periodizeUnit, periodizeUnit, ← hu.tsum_sub hv]
    exact eNorm_tsum_le_tsum_eNorm
  have hle := lintegral_mono_ae hpoint
  rw [lintegral_periodize_enorm (fun x ↦ f x - g x) (hf.sub hg)] at hle
  have heq := UnitAddCircle.lintegral_preimage 0 (fun u ↦ ‖F u - G u‖ₑ)
  rw [zero_add] at heq
  change _ = _ at heq
  rw [show (∫⁻ u : ℝ, ‖F (u : UnitAddCircle) - G (u : UnitAddCircle)‖ₑ ∂unitSegment) =
      ∫⁻ u : UnitAddCircle, ‖F u - G u‖ₑ from heq,
    volume_unit_eq_haar] at hle
  have hnorm (x : E) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by simp
  have hML : AEStronglyMeasurable (fun u : UnitAddCircle ↦ ‖F u - G u‖)
      AddCircle.haarAddCircle := (hF.sub hG).norm.1
  have hMR : AEStronglyMeasurable (fun x : ℝ ↦ ‖f x - g x‖) volume := (hf.sub hg).norm.1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x ↦ norm_nonneg _)) hML,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x ↦ norm_nonneg _)) hMR]
  simp_rw [hnorm]
  exact ENNReal.toReal_mono (hasFiniteIntegral_iff_eNorm.mp (hf.sub hg).hasFiniteIntegral).ne hle

/-- Scaling a real-line density to express mass in unit coordinates. -/
noncomputable def densityToUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  L • f (L * u)

theorem integrable_densityToUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hf : Integrable f) : Integrable (densityToUnit L f) := by
  exact ((integrable_comp_mul_left_iff f hL.ne').mpr hf).smul L

/-- Changing to unit coordinates preserves the L¹ distance between two densities. -/
theorem l1_densityToUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (f g : ℝ → E) :
    (∫ u, ‖densityToUnit L f u - densityToUnit L g u‖) = ∫ x, ‖f x - g x‖ := by
  simp only [densityToUnit, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x ↦ ‖f x - g x‖) L]
  simp only [abs_of_pos (inv_pos.mpr hL), smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- Uniform density on one physical period, relative to Lebesgue measure. -/
noncomputable def uniformPeriodDensity {E : Type*} [Zero E] [One E] [SMul ℝ E]
    (L : ℝ) : ℝ → E :=
  (Ioc 0 L).indicator (fun _ ↦ L⁻¹ • (1 : E))

theorem integrable_uniformPeriodDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [One E] (L : ℝ) : Integrable (uniformPeriodDensity (E := E) L) := by
  apply (integrableOn_const (show volume (Ioc (0 : ℝ) L) ≠ ∞ by simp)).integrable_indicator
  exact measurableSet_Ioc

theorem periodize_uniformPeriodDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [One E] {L : ℝ} (hL : 0 < L) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    periodizeUnit (densityToUnit L (uniformPeriodDensity (E := E) L)) u = 1 := by
  have hI (x : ℝ) : L * x ∈ Ioc (0 : ℝ) L ↔ x ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · intro hx
      exact ⟨pos_of_mul_pos_right hx.1 hL.le,
        (mul_le_mul_iff_right₀ hL).mp (by simpa only [mul_one] using hx.2)⟩
    · intro hx
      exact ⟨mul_pos hL hx.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hL.le⟩
  rw [periodizeUnit, tsum_eq_single (0 : ℤ)]
  · have hmem := (hI u).2 hu
    simp only [Int.cast_zero, add_zero, densityToUnit, uniformPeriodDensity,
      indicator_of_mem hmem, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  · intro n hn
    have hmem : ¬ L * (u + (n : ℝ)) ∈ Ioc (0 : ℝ) L := by
      rw [hI]
      intro hn'
      rcases lt_or_gt_of_ne hn with h | h
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith [hu.2, hn'.1]
      · have hle : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith [hu.1, hn'.2]
    simp only [densityToUnit, uniformPeriodDensity, indicator_of_notMem hmem, smul_zero]

/-- Comparing to the uniform law commutes with changing to unit coordinates and wrapping. -/
theorem wrappedL1_uniform_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [One E] {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hf : Integrable f)
    {F : UnitAddCircle → E} (hF : Integrable F AddCircle.haarAddCircle)
    (hFw : ∀ u ∈ Ioc (0 : ℝ) 1, F (u : UnitAddCircle) =
      periodizeUnit (densityToUnit L f) u) :
    (∫ u, ‖F u - 1‖ ∂AddCircle.haarAddCircle) ≤ ∫ x, ‖f x - uniformPeriodDensity L x‖ := by
  have h := wrappedL1_le (integrable_densityToUnit hL hf)
    (integrable_densityToUnit hL (integrable_uniformPeriodDensity L))
    hF (integrable_const (1 : E)) hFw
    (fun _ hu ↦ (periodize_uniformPeriodDensity hL hu).symm)
  rw [l1_densityToUnit hL] at h
  exact h

/-- For a bounded deviation from the uniform relative density, the chi-square
integral is bounded by its L¹ counterpart times the uniform bound. -/
theorem chiSquared_le_mul_l1 {E : Type*} [NormedAddCommGroup E] [One E]
    {u : UnitAddCircle → E} {C : ℝ}
    (hu : Integrable (fun v ↦ ‖u v - 1‖) AddCircle.haarAddCircle)
    (hC : ∀ᵐ v ∂AddCircle.haarAddCircle, ‖u v - 1‖ ≤ C) :
    (∫ v, ‖u v - 1‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      C * ∫ v, ‖u v - 1‖ ∂AddCircle.haarAddCircle := by
  have hpoint : ∀ᵐ v ∂AddCircle.haarAddCircle, ‖u v - 1‖ ^ 2 ≤ C * ‖u v - 1‖ := by
    filter_upwards [hC] with v hv
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  have hsq : Integrable (fun v ↦ ‖u v - 1‖ ^ 2) AddCircle.haarAddCircle := by
    have hp : AEStronglyMeasurable (fun v ↦ ‖u v - 1‖ ^ 2) AddCircle.haarAddCircle := by
      exact (show Continuous (fun x : ℝ ↦ x ^ 2) by fun_prop).comp_aestronglyMeasurable hu.1
    refine (hu.const_mul C).mono' hp ?_
    filter_upwards [hpoint] with v hv
    change ‖‖u v - 1‖ ^ 2‖ ≤ C * ‖u v - 1‖
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hv
  rw [← integral_const_mul C]
  exact integral_mono_ae hsq (hu.const_mul C) hpoint

/-- The real-line variance-one Gaussian mixture. -/
noncomputable def gaussianMixtureDensity {k : ℕ} (z w : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * gaussianPDFReal (z i) 1 t

theorem integrable_gaussianMixtureDensity {k : ℕ} (z w : Fin k → ℝ) :
    Integrable (gaussianMixtureDensity z w) := by
  exact integrable_finsetSum _ (fun i _ ↦ (integrable_gaussianPDFReal (z i) 1).const_mul (w i))

private theorem scaledGaussian_eq_densityToUnit (L z u : ℝ) :
    scaledGaussian L z u = densityToUnit L (fun t ↦ (gaussianPDFReal z 1 t : ℂ)) u := by
  simp only [scaledGaussian, ContinuousMap.coe_mk, densityToUnit,
    Complex.real_smul, gaussianPDFReal_def, NNReal.coe_one, mul_one, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_exp, div_eq_mul_inv, mul_assoc]

theorem wrappedGaussianMixture_eq_periodize {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (u : ℝ) :
    wrappedGaussianMixture L z w (u : UnitAddCircle) =
      periodizeUnit (densityToUnit L (fun t ↦ (gaussianMixtureDensity z w t : ℂ))) u := by
  have hs (i : Fin k) : Summable (fun n : ℤ ↦ (w i : ℂ) * scaledGaussian L (z i) (u + n)) :=
    (scaledGaussian_lattice_summable hL (z i) u).mul_left _
  calc
    _ = ∑ i, ∑' n : ℤ, (w i : ℂ) * scaledGaussian L (z i) (u + n) := by
      simp only [wrappedGaussianMixture, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, wrappedGaussian_eq_tsum hL, tsum_mul_left]
    _ = ∑' n : ℤ, ∑ i, (w i : ℂ) * scaledGaussian L (z i) (u + n) := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ hs i)]
    _ = _ := by
      apply tsum_congr
      intro n
      simp only [scaledGaussian_eq_densityToUnit, densityToUnit, Complex.real_smul,
        gaussianMixtureDensity, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private theorem uniformPeriodDensity_complex_eq (L x : ℝ) :
    uniformPeriodDensity (E := ℂ) L x = (uniformPeriodDensity (E := ℝ) L x : ℂ) := by
  by_cases hx : x ∈ Ioc (0 : ℝ) L
  · simp [uniformPeriodDensity, indicator_of_mem hx, Complex.real_smul]
  · simp [uniformPeriodDensity, indicator_of_notMem hx]

/-- The wrapped Gaussian mixture is within the real-line mixture's L¹ distance to the uniform law. -/
theorem wrappedGaussianMixture_l1_le {k : ℕ} {L : ℝ} (hL : 0 < L) (z w : Fin k → ℝ) :
    (∫ u, ‖wrappedGaussianMixture L z w u - 1‖ ∂AddCircle.haarAddCircle) ≤
      ∫ t, |gaussianMixtureDensity z w t - uniformPeriodDensity L t| := by
  have hf := (integrable_gaussianMixtureDensity z w).ofReal (𝕜 := ℂ)
  have hF : Integrable (wrappedGaussianMixture L z w : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (wrappedGaussianMixture L z w).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := wrappedL1_uniform_le hL hf hF (fun u _ ↦ wrappedGaussianMixture_eq_periodize hL z w u)
  refine h.trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    change ‖(gaussianMixtureDensity z w t : ℂ) - uniformPeriodDensity (E := ℂ) L t‖ = _
    rw [uniformPeriodDensity_complex_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- A uniform bound on the wrapped relative density converts physical L¹ convergence
to chi-square convergence on the circle. -/
theorem wrappedGaussianMixture_chiSquared_le {k : ℕ} {L B : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (hB : 0 ≤ B) (hBound : ∀ u, ‖wrappedGaussianMixture L z w u‖ ≤ B) :
    (∫ u, ‖wrappedGaussianMixture L z w u - 1‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (B + 1) * ∫ t, |gaussianMixtureDensity z w t - uniformPeriodDensity L t| := by
  have hcont : Continuous (fun u ↦ ‖wrappedGaussianMixture L z w u - 1‖) :=
    ((wrappedGaussianMixture L z w).continuous.sub continuous_const).norm
  have hInt := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have hdev (u : UnitAddCircle) : ‖wrappedGaussianMixture L z w u - 1‖ ≤ B + 1 := by
    exact (norm_sub_le _ _).trans (add_le_add (hBound u) (by simp))
  exact (chiSquared_le_mul_l1 hInt (ae_of_all _ hdev)).trans
    (mul_le_mul_of_nonneg_left (wrappedGaussianMixture_l1_le hL z w) (by linarith))

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity

import OMAStatements.S_mo_443003
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_443003

open OMA.S_mo_443003

/-! ### Section 1: Polar coordinates and integrability on the unit disk -/

private lemma polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  have h : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    ext p; exact polarCoord_symm_eq_mul_exp p
  change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

private lemma integral_ball_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (f : ℂ → E) :
    ∫ z in Metric.ball (0 : ℂ) R, f z =
      ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, p.1 • f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  rw [← integral_indicator polarCoord.open_target.measurableSet,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 1
  ext ⟨r, θ⟩
  by_cases h1 : (r, θ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π
  · have h2 : (r, θ) ∈ polarCoord.target := ⟨h1.1.1, h1.2⟩
    have hball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h1.1.1]
      exact h1.1.2
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem hball]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : (r, θ) ∈ polarCoord.target
    · have hnotball : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h2.1]
        intro hr
        exact h1 ⟨⟨h2.1, hr⟩, h2.2⟩
      rw [Set.indicator_of_mem h2, Set.indicator_of_notMem hnotball, smul_zero]
    · rw [Set.indicator_of_notMem h2]

private lemma lintegral_ball_polar (R : ℝ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in Metric.ball (0 : ℂ) R, f z =
      ∫⁻ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π,
        ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  rw [← lintegral_indicator polarCoord.open_target.measurableSet,
    ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 1
  ext ⟨r, θ⟩
  by_cases h1 : (r, θ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π
  · have h2 : (r, θ) ∈ polarCoord.target := ⟨h1.1.1, h1.2⟩
    have hball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h1.1.1]
      exact h1.1.2
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem hball, smul_eq_mul]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : (r, θ) ∈ polarCoord.target
    · have hnotball : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h2.1]
        intro hr
        exact h1 ⟨⟨h2.1, hr⟩, h2.2⟩
      rw [Set.indicator_of_mem h2, Set.indicator_of_notMem hnotball, smul_eq_mul, mul_zero]
    · rw [Set.indicator_of_notMem h2]

private lemma lintegral_inv_norm_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖w‖⁻¹ = ENNReal.ofReal (2 * π * R) := by
  rw [lintegral_ball_polar]
  have hcongr : ∀ p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π,
      ENNReal.ofReal p.1 * ENNReal.ofReal ‖Complex.polarCoord.symm p‖⁻¹ = 1 := by
    intro ⟨r, θ⟩ hp
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.1,
      ← ENNReal.ofReal_mul hp.1.1.le, mul_inv_cancel₀ hp.1.1.ne', ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
    setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hR]
  congr 1
  ring

private lemma lintegral_inv_sub_ball_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹ ≤ ENNReal.ofReal (4 * π) := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ (fun ζ : ℂ => ζ - z) ⁻¹' Metric.ball (0 : ℂ) 2 := by
    intro ζ hζ
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hζ hz
    calc ‖ζ - z‖ ≤ ‖ζ‖ + ‖z‖ := norm_sub_le ζ z
      _ < 1 + 1 := add_lt_add hζ hz
      _ = 2 := by norm_num
  have h1 : ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹ ≤
      ∫⁻ ζ in (fun ζ : ℂ => ζ - z) ⁻¹' Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖ζ - z‖⁻¹ :=
    lintegral_mono_set hsub
  have hmeas_pre : MeasurableSet ((fun ζ : ℂ => ζ - z) ⁻¹' Metric.ball (0 : ℂ) 2) :=
    measurableSet_ball.preimage (continuous_id.sub continuous_const).measurable
  have h2 : ∫⁻ ζ in (fun ζ : ℂ => ζ - z) ⁻¹' Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖ζ - z‖⁻¹ =
      ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖w‖⁻¹ := by
    rw [← lintegral_indicator hmeas_pre, ← lintegral_indicator measurableSet_ball]
    have hmp : MeasurePreserving (fun ζ : ℂ => ζ - z) volume volume :=
      measurePreserving_sub_right volume z
    have h := hmp.lintegral_comp_emb (measurableEmbedding_subRight z)
      (fun w => (Metric.ball (0 : ℂ) 2).indicator (fun w => ENNReal.ofReal ‖w‖⁻¹) w)
    rw [← h]
    congr 1
  calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹
      ≤ ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖w‖⁻¹ := h2 ▸ h1
    _ = ENNReal.ofReal (2 * π * 2) := lintegral_inv_norm_ball (by norm_num)
    _ = ENNReal.ofReal (4 * π) := by congr 1; ring

private lemma volume_ball_zero_one :
    volume (Metric.ball (0 : ℂ) 1) = ENNReal.ofReal π := by
  have h1 : ∫⁻ _z in Metric.ball (0 : ℂ) 1, (1 : ℝ≥0∞) = volume (Metric.ball (0 : ℂ) 1) := by
    simp
  rw [← h1, lintegral_ball_polar]
  simp only [mul_one, Measure.volume_eq_prod]
  rw [← Measure.prod_restrict,
    MeasureTheory.lintegral_prod (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1)
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal]
  have hIoo : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
    have hint : IntegrableOn (fun r : ℝ => r) (Set.Ioo (0 : ℝ) 1) volume :=
      continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun r : ℝ => r) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => hr.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hid : ∫ r in (0 : ℝ)..1, r = 1 / 2 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r := by
        intro r _
        simpa using (hasDerivAt_pow 2 r).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [hid]
  rw [hIoo, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private lemma lintegral_inv_one_sub_conj_mul_ball_le (z : ℂ) :
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹ ≤
      ENNReal.ofReal (12 * π) := by
  by_cases hz_half : ‖z‖ ≤ 1 / 2
  · calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹
        ≤ ∫⁻ _ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal 2 := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
          rw [Metric.mem_ball, dist_zero_right] at hζ
          refine ENNReal.ofReal_le_ofReal ?_
          have hnorm : (1 / 2 : ℝ) ≤ ‖1 - starRingEnd ℂ ζ * z‖ := by
            have hprod : ‖starRingEnd ℂ ζ * z‖ ≤ 1 / 2 := by
              rw [norm_mul, RCLike.norm_conj]
              nlinarith [norm_nonneg ζ, norm_nonneg z]
            have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ζ * z)
            rw [norm_one] at htri
            linarith
          have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hnorm
          simpa using h
      _ = ENNReal.ofReal 2 * volume (Metric.ball (0 : ℂ) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * π) := by
          rw [volume_ball_zero_one, ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (12 * π) := ENNReal.ofReal_le_ofReal (by linarith [Real.pi_pos])
  · push Not at hz_half
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz_half
      linarith
    have hpt : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹ ≤
          ENNReal.ofReal 2 * ENNReal.ofReal ‖starRingEnd ℂ ζ - z⁻¹‖⁻¹ := by
      intro ζ _
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : 1 - starRingEnd ℂ ζ * z = -(z * (starRingEnd ℂ ζ - z⁻¹)) := by
        field_simp [hz0]
        ring
      rw [heq, norm_neg, norm_mul, mul_inv]
      have h1 : ‖z‖⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz_half.le
        simpa using this
      exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (norm_nonneg _))
    have hconj_mp : MeasurePreserving (starRingEnd ℂ) volume volume :=
      Complex.conjLIE.measurePreserving
    have hsub : Metric.ball (0 : ℂ) 1 ⊆ (fun w : ℂ => w - z⁻¹) ⁻¹' Metric.ball (0 : ℂ) 3 := by
      intro w hw
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hzi : ‖z⁻¹‖ < 2 := by
        rw [norm_inv]
        have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz_half
        simpa using this
      calc ‖w - z⁻¹‖ ≤ ‖w‖ + ‖z⁻¹‖ := norm_sub_le w z⁻¹
        _ < 1 + 2 := add_lt_add hw hzi
        _ = 3 := by norm_num
    have hconj_eq : ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖starRingEnd ℂ ζ - z⁻¹‖⁻¹ =
        ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖w - z⁻¹‖⁻¹ := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      have h := hconj_mp.lintegral_comp_emb
        Complex.conjCLE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun w => (Metric.ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal ‖w - z⁻¹‖⁻¹) w)
      rw [← h]
      congr 1
      ext ζ
      have hiff : starRingEnd ℂ ζ ∈ Metric.ball (0 : ℂ) 1 ↔ ζ ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball]
      by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1 <;> simp [hζ, hiff]
    have hmeas_pre3 : MeasurableSet ((fun w : ℂ => w - z⁻¹) ⁻¹' Metric.ball (0 : ℂ) 3) :=
      measurableSet_ball.preimage (continuous_id.sub continuous_const).measurable
    have htrans : ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖w - z⁻¹‖⁻¹ ≤
        ENNReal.ofReal (6 * π) := by
      calc ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖w - z⁻¹‖⁻¹
          ≤ ∫⁻ w in (fun w : ℂ => w - z⁻¹) ⁻¹' Metric.ball (0 : ℂ) 3,
              ENNReal.ofReal ‖w - z⁻¹‖⁻¹ := lintegral_mono_set hsub
        _ = ∫⁻ u in Metric.ball (0 : ℂ) 3, ENNReal.ofReal ‖u‖⁻¹ := by
            rw [← lintegral_indicator hmeas_pre3, ← lintegral_indicator measurableSet_ball]
            have h := (measurePreserving_sub_right volume z⁻¹).lintegral_comp_emb
              (measurableEmbedding_subRight z⁻¹)
              (fun u => (Metric.ball (0 : ℂ) 3).indicator (fun u => ENNReal.ofReal ‖u‖⁻¹) u)
            rw [← h]
            congr 1
        _ = ENNReal.ofReal (2 * π * 3) := lintegral_inv_norm_ball (by norm_num)
        _ = ENNReal.ofReal (6 * π) := by congr 1; ring
    calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹
        ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal 2 * ENNReal.ofReal ‖starRingEnd ℂ ζ - z⁻¹‖⁻¹ :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal 2 *
            ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖starRingEnd ℂ ζ - z⁻¹‖⁻¹ :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp
              ((Complex.continuous_conj.sub continuous_const).norm.measurable.inv))
      _ = ENNReal.ofReal 2 * ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖w - z⁻¹‖⁻¹ := by
          rw [hconj_eq]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (6 * π) := mul_le_mul' le_rfl htrans
      _ = ENNReal.ofReal (12 * π) := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

private lemma integral_exp_mul_I_Ioo (k : ℤ) :
    ∫ θ in Set.Ioo (-π) π, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  split_ifs with hk
  · subst hk
    simp [sub_neg_eq_add, two_mul]
  · let c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-π) π,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 := h1.cexp.div_const c
      have h3 : Complex.exp (c * (θ : ℂ)) * c / c =
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hc]
        congr 1; dsimp only [c]; ring
      rwa [h3] at h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume (-π) π :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable
        (-π) π
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiff : Complex.exp (c * (π : ℂ)) = Complex.exp (c * ((-π : ℝ) : ℂ)) := by
      have h1 : c * (π : ℂ) = c * ((-π : ℝ) : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hdiff, sub_self]

/-! ### Section 2: Bergman kernel integral identity and Part 1 -/

private lemma integral_disk_conj_pow_div_sub {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ∫ w in Metric.ball (0 : ℂ) 1, (starRingEnd ℂ w) ^ n / (ζ - w) =
      (π : ℂ) * (starRingEnd ℂ ζ) ^ (n + 1) / (n + 1 : ℂ) := by
  have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ => p.1 • ((starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n /
        (ζ - Complex.polarCoord.symm p)))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π) volume := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => p.1 • ((starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n /
          (ζ - Complex.polarCoord.symm p)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π)) := by
      have h1 : Measurable (fun p : ℝ × ℝ => (starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n) :=
        ((Complex.continuous_conj.comp continuous_complex_polarCoord_symm).pow n).measurable
      have h2 : Measurable (fun p : ℝ × ℝ => (ζ - Complex.polarCoord.symm p)⁻¹) :=
        (continuous_const.sub continuous_complex_polarCoord_symm).measurable.inv
      have hfun : (fun p : ℝ × ℝ => p.1 • ((starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n /
          (ζ - Complex.polarCoord.symm p))) =
          fun p : ℝ × ℝ => p.1 • ((starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n *
            (ζ - Complex.polarCoord.symm p)⁻¹) := by
        ext p; rw [div_eq_mul_inv]
      rw [hfun]
      exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π,
        ‖p.1 • ((starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n /
          (ζ - Complex.polarCoord.symm p))‖ₑ ≤
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π,
          ENNReal.ofReal p.1 * ENNReal.ofReal ‖Complex.polarCoord.symm p - ζ‖⁻¹ := by
      refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨r, θ⟩ hp => ?_
      rw [← ofReal_norm,
        norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1, norm_div, norm_pow, RCLike.norm_conj,
        Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, norm_sub_rev,
        ← ENNReal.ofReal_mul hp.1.1.le, div_eq_mul_inv]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr1 : r ^ n ≤ 1 := pow_le_one₀ hp.1.1.le hp.1.2.le
      dsimp only
      have h1 : r ^ n * ‖Complex.polarCoord.symm (r, θ) - ζ‖⁻¹ ≤
          1 * ‖Complex.polarCoord.symm (r, θ) - ζ‖⁻¹ :=
        mul_le_mul_of_nonneg_right hr1 (inv_nonneg.mpr (norm_nonneg _))
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 hp.1.1.le
    refine lt_of_le_of_lt hle ?_
    rw [← lintegral_ball_polar 1 (fun w => ENNReal.ofReal ‖w - ζ‖⁻¹)]
    exact lt_of_le_of_lt (lintegral_inv_sub_ball_le hζ) ENNReal.ofReal_lt_top
  rw [integral_ball_polar, Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hinner_lt : ∀ r : ℝ, 0 < r → r < ‖ζ‖ →
      ∫ θ in Set.Ioo (-π) π,
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ))) =
        (2 * π : ℂ) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1)) := by
    intro r hr0 hrζ
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hrζ; linarith
    let term : ℕ → ℝ → ℂ := fun k θ =>
      ((r : ℂ) ^ (n + k + 1) / ζ ^ (k + 1)) *
        Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hsum : ∀ θ : ℝ,
        HasSum (fun k : ℕ => term k θ)
          (r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            (ζ - Complex.polarCoord.symm (r, θ)))) := by
      intro θ
      have hw : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
        polarCoord_symm_eq_mul_exp (r, θ)
      have hratio : ‖Complex.polarCoord.symm (r, θ) / ζ‖ < 1 := by
        rw [norm_div, Complex.norm_polarCoord_symm, abs_of_pos hr0, div_lt_one (norm_pos_iff.mpr hζ0)]
        exact hrζ
      have hgeom := hasSum_geometric_of_norm_lt_one hratio
      have hmul := hgeom.mul_left
        ((r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n / ζ)
      have htarget : (r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n / ζ *
          (1 - Complex.polarCoord.symm (r, θ) / ζ)⁻¹ =
          r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            (ζ - Complex.polarCoord.symm (r, θ))) := by
        rw [Complex.real_smul]
        have h1 : 1 - Complex.polarCoord.symm (r, θ) / ζ =
            (ζ - Complex.polarCoord.symm (r, θ)) / ζ := by field_simp [hζ0]
        rw [h1]
        field_simp [hζ0]
      rw [htarget] at hmul
      refine hmul.congr_fun fun k => ?_
      dsimp only [term]
      rw [hw, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_pow, div_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_eq : Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) *
          Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hpow_r : (r : ℂ) * (r : ℂ) ^ n * (r : ℂ) ^ k = (r : ℂ) ^ (n + k + 1) := by
        rw [pow_succ, pow_add]; ring
      have hpow_ζ : ζ * ζ ^ k = ζ ^ (k + 1) := by rw [pow_succ]; ring
      symm
      calc (r : ℂ) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I))) / ζ *
            ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) / ζ ^ k)
          = ((r : ℂ) * (r : ℂ) ^ n * (r : ℂ) ^ k) / (ζ * ζ ^ k) *
              (Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) *
                Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = (r : ℂ) ^ (n + k + 1) / ζ ^ (k + 1) *
              Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [hpow_r, hpow_ζ, hexp_eq]
    have hfun : (fun θ : ℝ =>
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ)))) =
        fun θ : ℝ => ∑' k : ℕ, term k θ := by
      ext θ; exact (hsum θ).tsum_eq.symm
    rw [hfun]
    have hint_term : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioo (-π) π) volume := by
      intro k
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioo_subset_Icc_self
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousOn
    rw [integral_tsum (fun k => (hint_term k).aestronglyMeasurable) (by
      have hterm_norm : ∀ k : ℕ,
          ∫⁻ θ in Set.Ioo (-π) π, ‖term k θ‖ₑ =
            ENNReal.ofReal ((2 * π) * (r ^ (n + 1) / ‖ζ‖) * (r / ‖ζ‖) ^ k) := by
        intro k
        have hconst : ∀ θ : ℝ, ‖term k θ‖ₑ =
            ENNReal.ofReal ((r ^ (n + 1) / ‖ζ‖) * (r / ‖ζ‖) ^ k) := by
          intro θ
          rw [← ofReal_norm]
          dsimp only [term]
          have hexp1 : ‖Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have harg : ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
                ((((k : ℤ) - (n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp1, mul_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0, div_pow]
          congr 1
          rw [pow_add, pow_succ, pow_succ]
          ring
        simp_rw [hconst]
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hterm_norm]
      have hgeom_real : Summable (fun k : ℕ => (2 * π) * (r ^ (n + 1) / ‖ζ‖) * (r / ‖ζ‖) ^ k) :=
        (summable_geometric_of_lt_one (by positivity)
          ((div_lt_one (norm_pos_iff.mpr hζ0)).mpr hrζ)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom_real]
      exact ENNReal.ofReal_ne_top)]
    have heval : ∀ k : ℕ, ∫ θ in Set.Ioo (-π) π, term k θ =
        if k = n then (2 * π : ℂ) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1)) else 0 := by
      intro k
      dsimp only [term]
      rw [integral_const_mul, integral_exp_mul_I_Ioo]
      split_ifs with h1 h2 h2
      · subst h2; rw [two_mul]; ring
      · exact absurd (Int.ofNat.inj (sub_eq_zero.mp h1)) h2
      · subst h2; simp at h1
      · simp
    simp_rw [heval]
    rw [tsum_ite_eq]
  have hinner_gt : ∀ r : ℝ, ‖ζ‖ < r → r < 1 →
      ∫ θ in Set.Ioo (-π) π,
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ))) = 0 := by
    intro r hrζ _hr1
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg ζ) hrζ
    let term : ℕ → ℝ → ℂ := fun k θ =>
      -(((r : ℂ) ^ n * ζ ^ k) / (r : ℂ) ^ k) *
        Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hsum : ∀ θ : ℝ,
        HasSum (fun k : ℕ => term k θ)
          (r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            (ζ - Complex.polarCoord.symm (r, θ)))) := by
      intro θ
      have hw : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
        polarCoord_symm_eq_mul_exp (r, θ)
      have hw0 : Complex.polarCoord.symm (r, θ) ≠ 0 := by
        rw [hw]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
      have hratio : ‖ζ / Complex.polarCoord.symm (r, θ)‖ < 1 := by
        rw [norm_div, Complex.norm_polarCoord_symm, abs_of_pos hr0, div_lt_one hr0]
        exact hrζ
      have hgeom := hasSum_geometric_of_norm_lt_one hratio
      have hmul := hgeom.mul_left
        (-((r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          Complex.polarCoord.symm (r, θ)))
      have htarget : -((r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          Complex.polarCoord.symm (r, θ)) * (1 - ζ / Complex.polarCoord.symm (r, θ))⁻¹ =
          r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            (ζ - Complex.polarCoord.symm (r, θ))) := by
        rw [Complex.real_smul]
        have h1 : 1 - ζ / Complex.polarCoord.symm (r, θ) =
            (Complex.polarCoord.symm (r, θ) - ζ) / Complex.polarCoord.symm (r, θ) := by
          field_simp [hw0]
        rw [h1]
        have h2 : ζ - Complex.polarCoord.symm (r, θ) = -(Complex.polarCoord.symm (r, θ) - ζ) := by
          ring
        rw [h2]
        field_simp [hw0]
      rw [htarget] at hmul
      refine hmul.congr_fun fun k => ?_
      dsimp only [term]
      rw [hw, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_pow, div_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_eq : Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) /
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) =
          Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_sub]
        congr 1; push_cast; ring
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      symm
      calc -((r : ℂ) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I))) /
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (ζ ^ k / ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))))
          = -(((r : ℂ) ^ n * ζ ^ k) / (r : ℂ) ^ k) *
              (Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) /
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)))) := by
            field_simp [hrC, Complex.exp_ne_zero]
        _ = -(((r : ℂ) ^ n * ζ ^ k) / (r : ℂ) ^ k) *
              Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [hexp_eq]
    have hfun : (fun θ : ℝ =>
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ)))) =
        fun θ : ℝ => ∑' k : ℕ, term k θ := by
      ext θ; exact (hsum θ).tsum_eq.symm
    rw [hfun]
    have hint_term : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioo (-π) π) volume := by
      intro k
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioo_subset_Icc_self
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousOn
    rw [integral_tsum (fun k => (hint_term k).aestronglyMeasurable) (by
      have hterm_norm : ∀ k : ℕ,
          ∫⁻ θ in Set.Ioo (-π) π, ‖term k θ‖ₑ =
            ENNReal.ofReal ((2 * π) * r ^ n * (‖ζ‖ / r) ^ k) := by
        intro k
        have hconst : ∀ θ : ℝ, ‖term k θ‖ₑ =
            ENNReal.ofReal (r ^ n * (‖ζ‖ / r) ^ k) := by
          intro θ
          rw [← ofReal_norm]
          dsimp only [term]
          have hexp1 : ‖Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have harg : (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
                ((((-(n + k + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp1, mul_one, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_pow]
          congr 1; ring
        simp_rw [hconst]
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hterm_norm]
      have hgeom_real : Summable (fun k : ℕ => (2 * π) * r ^ n * (‖ζ‖ / r) ^ k) :=
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hrζ)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom_real]
      exact ENNReal.ofReal_ne_top)]
    have heval : ∀ k : ℕ, ∫ θ in Set.Ioo (-π) π, term k θ = 0 := by
      intro k
      dsimp only [term]
      rw [integral_const_mul, integral_exp_mul_I_Ioo]
      have hne : -(n + k + 1 : ℤ) ≠ 0 := by omega
      rw [if_neg hne, mul_zero]
    simp_rw [heval, tsum_zero]
  have hae : ∀ᵐ r ∂volume, r ∈ Set.Ioo (0 : ℝ) 1 →
      (∫ θ in Set.Ioo (-π) π,
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ)))) =
      (Set.Ioo (0 : ℝ) ‖ζ‖).indicator
        (fun r => (2 * π : ℂ) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1))) r := by
    have hne : ∀ᵐ r ∂volume, r ≠ ‖ζ‖ := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with r hneq hr
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) ‖ζ‖ from ⟨hr.1, hlt⟩)]
      exact hinner_lt r hr.1 hlt
    · rw [Set.indicator_of_notMem (fun h => not_lt_of_gt hgt h.2)]
      exact hinner_gt r hgt hr.2
  rw [setIntegral_congr_ae measurableSet_Ioo hae]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hζ_norm.le)]
  by_cases hζ0 : ζ = 0
  · subst hζ0
    simp
  · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hfun : (fun r : ℝ => (2 * π : ℂ) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1))) =
        fun r : ℝ => ((2 * π : ℂ) / ζ ^ (n + 1)) * ((r ^ (2 * n + 1) : ℝ) : ℂ) := by
      ext r; push_cast; ring
    have hint_pow : ∫ r in (0 : ℝ)..‖ζ‖, r ^ (2 * n + 1) =
        (‖ζ‖ ^ (2 * n + 1 + 1) - (0 : ℝ) ^ (2 * n + 1 + 1)) / (2 * n + 1 + 1 : ℝ) := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) ‖ζ‖,
          HasDerivAt (fun t : ℝ => t ^ (2 * n + 1 + 1) / (2 * n + 1 + 1 : ℝ))
            (r ^ (2 * n + 1)) r := by
        intro r _
        have h1 := (hasDerivAt_pow (2 * n + 1 + 1) r).div_const (2 * n + 1 + 1 : ℝ)
        have hne : (2 * n + 1 + 1 : ℝ) ≠ 0 := by positivity
        simpa [Nat.cast_add, mul_div_cancel_left₀ _ hne] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow _).intervalIntegrable _ _), sub_div]
    rw [hfun, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hnorm_pos.le, intervalIntegral.integral_ofReal,
      hint_pow]
    have hnorm_sq : ((‖ζ‖ : ℂ) ^ (2 * n + 2)) = ζ ^ (n + 1) * (starRingEnd ℂ ζ) ^ (n + 1) := by
      have h1 : (‖ζ‖ : ℂ) ^ 2 = ζ * starRingEnd ℂ ζ := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
      rw [h2, pow_mul, h1, mul_pow]
    have hzero : (0 : ℝ) ^ (2 * n + 1 + 1) = 0 := zero_pow (by omega)
    rw [hzero, sub_zero]
    push_cast
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, hnorm_sq]
    have hden1 : (2 * (n : ℂ) + 1 + 1) ≠ 0 := by
      have : (0 : ℝ) < 2 * (n : ℝ) + 1 + 1 := by positivity
      exact_mod_cast this.ne'
    have hden2 : ((n : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    have hpow0 : ζ ^ (n + 1) ≠ 0 := pow_ne_zero _ hζ0
    field_simp [hpow0, hden1, hden2]
    ring

private lemma integral_disk_bergmanKernel_div_sub {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ∫ w in Metric.ball (0 : ℂ) 1, bergmanKernel z w / (ζ - w) =
      starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z) := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
  let term : ℕ → ℂ → ℂ := fun n w =>
    (π : ℂ)⁻¹ * ((n + 1 : ℂ) * z ^ n * ((starRingEnd ℂ w) ^ n / (ζ - w)))
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ => term n w) (bergmanKernel z w / (ζ - w)) := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hw
    have hzw : ‖z * starRingEnd ℂ w‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg w]
    have hgeom : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (z * starRingEnd ℂ w) ^ n)
        ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by
      have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hzw
      have h2 := hasSum_geometric_of_norm_lt_one hzw
      have hadd := h1.add h2
      have hsum_eq : (z * starRingEnd ℂ w) / (1 - z * starRingEnd ℂ w) ^ 2 +
          (1 - z * starRingEnd ℂ w)⁻¹ = ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by
        have hne : 1 - z * starRingEnd ℂ w ≠ 0 := by
          intro h
          have : ‖z * starRingEnd ℂ w‖ = 1 := by
            rw [show z * starRingEnd ℂ w = 1 from (sub_eq_zero.mp h).symm, norm_one]
          linarith
        field_simp [hne]
        ring
      rw [hsum_eq] at hadd
      refine hadd.congr_fun fun n => ?_
      push_cast; ring
    have hmul := (hgeom.mul_left (π : ℂ)⁻¹).mul_right (ζ - w)⁻¹
    have htarget : (π : ℂ)⁻¹ * ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ * (ζ - w)⁻¹ =
        bergmanKernel z w / (ζ - w) := by
      unfold bergmanKernel
      rw [mul_inv, div_eq_mul_inv]
    rw [htarget] at hmul
    refine hmul.congr_fun fun n => ?_
    dsimp only [term]
    rw [mul_pow, div_eq_mul_inv]
    push_cast; ring
  have hcongr : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      bergmanKernel z w / (ζ - w) = ∑' n : ℕ, term n w :=
    fun w hw => (hsum w hw).tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_ball hcongr]
  have hint_term : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    intro n
    have hmeas : Measurable (term n) := by
      dsimp only [term]
      have hfun : (fun w : ℂ => (π : ℂ)⁻¹ * ((n + 1 : ℂ) * z ^ n * ((starRingEnd ℂ w) ^ n / (ζ - w)))) =
          fun w : ℂ => (π : ℂ)⁻¹ * ((n + 1 : ℂ) * z ^ n * ((starRingEnd ℂ w) ^ n * (ζ - w)⁻¹)) := by
        ext w; rw [div_eq_mul_inv]
      rw [hfun]
      exact measurable_const.mul (measurable_const.mul
        (((Complex.continuous_conj.pow n).measurable).mul
          (continuous_const.sub continuous_id).measurable.inv))
    exact hmeas.aestronglyMeasurable
  have htsum_ne : ∑' n : ℕ, ∫⁻ w in Metric.ball (0 : ℂ) 1, ‖term n w‖ₑ ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ w in Metric.ball (0 : ℂ) 1, ‖term n w‖ₑ ≤
        ENNReal.ofReal (4 * ((n : ℝ) + 1) * ‖z‖ ^ n) := by
      intro n
      calc ∫⁻ w in Metric.ball (0 : ℂ) 1, ‖term n w‖ₑ
          ≤ ∫⁻ w in Metric.ball (0 : ℂ) 1,
              ENNReal.ofReal (π⁻¹ * ((n : ℝ) + 1) * ‖z‖ ^ n) * ENNReal.ofReal ‖w - ζ‖⁻¹ := by
            refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
            rw [Metric.mem_ball, dist_zero_right] at hw
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            dsimp only [term]
            rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos Real.pi_pos, norm_pow, norm_div, norm_pow, RCLike.norm_conj,
              norm_sub_rev, div_eq_mul_inv]
            have hnp : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
              rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            rw [hnp]
            refine ENNReal.ofReal_le_ofReal ?_
            have hw1 : ‖w‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg w) hw.le
            have hnonneg : 0 ≤ π⁻¹ * (((n : ℝ) + 1) * ‖z‖ ^ n) * ‖w - ζ‖⁻¹ := by positivity
            calc π⁻¹ * (((n : ℝ) + 1) * ‖z‖ ^ n * (‖w‖ ^ n * ‖w - ζ‖⁻¹))
                = π⁻¹ * (((n : ℝ) + 1) * ‖z‖ ^ n) * ‖w - ζ‖⁻¹ * ‖w‖ ^ n := by ring
              _ ≤ π⁻¹ * (((n : ℝ) + 1) * ‖z‖ ^ n) * ‖w - ζ‖⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hw1 hnonneg
              _ = π⁻¹ * ((n : ℝ) + 1) * ‖z‖ ^ n * ‖w - ζ‖⁻¹ := by ring
        _ = ENNReal.ofReal (π⁻¹ * ((n : ℝ) + 1) * ‖z‖ ^ n) *
              ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖w - ζ‖⁻¹ :=
            lintegral_const_mul _
              (ENNReal.measurable_ofReal.comp
                ((continuous_id.sub continuous_const).norm.measurable.inv))
        _ ≤ ENNReal.ofReal (π⁻¹ * ((n : ℝ) + 1) * ‖z‖ ^ n) * ENNReal.ofReal (4 * π) :=
            mul_le_mul' le_rfl (lintegral_inv_sub_ball_le hζ)
        _ = ENNReal.ofReal (4 * ((n : ℝ) + 1) * ‖z‖ ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [Real.pi_ne_zero]
    have hsum_real : Summable (fun n : ℕ => 4 * ((n : ℝ) + 1) * ‖z‖ ^ n) := by
      have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one
        (show ‖(‖z‖ : ℝ)‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)])).summable.mul_left (4 : ℝ)
      have h2 := (summable_geometric_of_lt_one (norm_nonneg z) hz_norm).mul_left (4 : ℝ)
      exact (h1.add h2).congr fun n => by ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hint_term htsum_ne]
  have heval : ∀ n : ℕ, ∫ w in Metric.ball (0 : ℂ) 1, term n w =
      starRingEnd ℂ ζ * (starRingEnd ℂ ζ * z) ^ n := by
    intro n
    dsimp only [term]
    rw [integral_const_mul, integral_const_mul, integral_disk_conj_pow_div_sub hζ n]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn1 : (n + 1 : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    rw [mul_pow, pow_succ]
    field_simp [hpi, hn1]
  simp_rw [heval]
  have hζz : ‖starRingEnd ℂ ζ * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hζz, div_eq_mul_inv]

private lemma bergmanProj_cauchyTransform_eq {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bergmanProj (cauchyTransform u) z =
      -(π : ℂ)⁻¹ *
        ∫ ζ in Metric.ball (0 : ℂ) 1, (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hM 0 (Metric.mem_ball_self zero_lt_one))
  unfold bergmanProj cauchyTransform
  have h1 : (fun w : ℂ => bergmanKernel z w * (-(π : ℂ)⁻¹ *
      ∫ ζ in Metric.ball (0 : ℂ) 1, u ζ / (ζ - w))) =
      fun w : ℂ => -(π : ℂ)⁻¹ *
        ∫ ζ in Metric.ball (0 : ℂ) 1, bergmanKernel z w * (u ζ / (ζ - w)) := by
    ext w
    rw [← mul_assoc, mul_comm (bergmanKernel z w), mul_assoc, ← integral_const_mul]
  rw [h1, integral_const_mul]
  congr 1
  have hint_prod : Integrable
      (Function.uncurry fun w ζ : ℂ => bergmanKernel z w * (u ζ / (ζ - w)))
      ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod (volume.restrict (Metric.ball (0 : ℂ) 1))) := by
    have hK_cont : ContinuousOn (fun w : ℂ => bergmanKernel z w) (Metric.ball (0 : ℂ) 1) := by
      unfold bergmanKernel
      refine ContinuousOn.inv₀ (continuousOn_const.mul ((continuousOn_const.sub
        (continuousOn_const.mul Complex.continuous_conj.continuousOn)).pow 2)) fun w hw => ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero 2 ?_)
      intro h
      have h1 : ‖z * starRingEnd ℂ w‖ = 1 := by
        rw [show z * starRingEnd ℂ w = 1 from (sub_eq_zero.mp h).symm, norm_one]
      rw [norm_mul, RCLike.norm_conj] at h1
      nlinarith [norm_nonneg z, norm_nonneg w]
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun w ζ : ℂ => bergmanKernel z w * (u ζ / (ζ - w)))
        ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod
          (volume.restrict (Metric.ball (0 : ℂ) 1))) := by
      have hK_m : AEStronglyMeasurable (fun p : ℂ × ℂ => bergmanKernel z p.1)
          ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod
            (volume.restrict (Metric.ball (0 : ℂ) 1))) :=
        (hK_cont.aestronglyMeasurable measurableSet_ball).comp_fst
      have hu_m : AEStronglyMeasurable (fun p : ℂ × ℂ => u p.2)
          ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod
            (volume.restrict (Metric.ball (0 : ℂ) 1))) :=
        hu_meas.comp_snd
      have hsub_m : AEStronglyMeasurable (fun p : ℂ × ℂ => (p.2 - p.1)⁻¹)
          ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod
            (volume.restrict (Metric.ball (0 : ℂ) 1))) :=
        (continuous_snd.sub continuous_fst).measurable.inv.aestronglyMeasurable
      have hfun : (Function.uncurry fun w ζ : ℂ => bergmanKernel z w * (u ζ / (ζ - w))) =
          fun p : ℂ × ℂ => bergmanKernel z p.1 * (u p.2 * (p.2 - p.1)⁻¹) := by
        ext ⟨w, ζ⟩; simp [Function.uncurry, div_eq_mul_inv]
      rw [hfun]
      exact hK_m.mul (hu_m.mul hsub_m)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, MeasureTheory.lintegral_prod _ hmeas.enorm]
    have hK_bound : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖bergmanKernel z w‖ ≤ (π * (1 - ‖z‖) ^ 2)⁻¹ := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      unfold bergmanKernel
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_pow]
      refine inv_anti₀ (mul_pos Real.pi_pos (sq_pos_of_pos (sub_pos.mpr hz_norm))) ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have h1 : 1 - ‖z‖ ≤ ‖1 - z * starRingEnd ℂ w‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (z * starRingEnd ℂ w)
        rw [norm_one, norm_mul, RCLike.norm_conj] at htri
        nlinarith [norm_nonneg z, norm_nonneg w]
      nlinarith [sub_pos.mpr hz_norm]
    have hinner : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖bergmanKernel z w * (u ζ / (ζ - w))‖ₑ ≤
          ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M * (4 * π)) := by
      intro w hw
      calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖bergmanKernel z w * (u ζ / (ζ - w))‖ₑ
          ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
              ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M) * ENNReal.ofReal ‖ζ - w‖⁻¹ := by
            refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
              norm_mul, norm_div, div_eq_mul_inv]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := mul_le_mul (hK_bound w hw) (hM ζ hζ) (norm_nonneg _) (by positivity)
            nlinarith [inv_nonneg.mpr (norm_nonneg (ζ - w))]
        _ = ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M) *
              ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - w‖⁻¹ :=
            lintegral_const_mul _
              (ENNReal.measurable_ofReal.comp
                ((continuous_id.sub continuous_const).norm.measurable.inv))
        _ ≤ ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M) * ENNReal.ofReal (4 * π) :=
            mul_le_mul' le_rfl (lintegral_inv_sub_ball_le hw)
        _ = ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M * (4 * π)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    calc ∫⁻ w in Metric.ball (0 : ℂ) 1,
          ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖bergmanKernel z w * (u ζ / (ζ - w))‖ₑ
        ≤ ∫⁻ _w in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M * (4 * π)) :=
          setLIntegral_mono' measurableSet_ball hinner
      _ = ENNReal.ofReal ((π * (1 - ‖z‖) ^ 2)⁻¹ * M * (4 * π)) * volume (Metric.ball (0 : ℂ) 1) :=
          setLIntegral_const _ _
      _ < ⊤ := by
          rw [volume_ball_zero_one]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have hfun : (fun w : ℂ => bergmanKernel z w * (u ζ / (ζ - w))) =
      fun w : ℂ => (bergmanKernel z w / (ζ - w)) * u ζ := by
    ext w; ring
  rw [hfun, integral_mul_const, integral_disk_bergmanKernel_div_sub hz hζ]

private lemma canonicalSol_eq_sub_bergmanProj {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    canonicalSol u z = cauchyTransform u z - bergmanProj (cauchyTransform u) z := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hM 0 (Metric.mem_ball_self zero_lt_one))
  rw [bergmanProj_cauchyTransform_eq hu_meas hM hz]
  unfold canonicalSol cauchyTransform
  rw [← mul_sub]
  congr 1
  have hint1 : IntegrableOn (fun ζ : ℂ => u ζ / (ζ - z)) (Metric.ball (0 : ℂ) 1) volume := by
    have hmeas : AEStronglyMeasurable (fun ζ : ℂ => u ζ / (ζ - z))
        (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      have hfun : (fun ζ : ℂ => u ζ / (ζ - z)) = fun ζ : ℂ => u ζ * (ζ - z)⁻¹ := by
        ext ζ; rw [div_eq_mul_inv]
      rw [hfun]
      exact hu_meas.mul (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖u ζ / (ζ - z)‖ₑ
        ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal M * ENNReal.ofReal ‖ζ - z‖⁻¹ := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hM0, norm_div, div_eq_mul_inv]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hM ζ hζ) (inv_nonneg.mpr (norm_nonneg _)))
      _ = ENNReal.ofReal M * ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹ :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp
              ((continuous_id.sub continuous_const).norm.measurable.inv))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (4 * π) :=
          mul_le_mul' le_rfl (lintegral_inv_sub_ball_le hz)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint2 : IntegrableOn (fun ζ : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ)
      (Metric.ball (0 : ℂ) 1) volume := by
    have hmeas : AEStronglyMeasurable
        (fun ζ : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      have hfun : (fun ζ : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ) =
          fun ζ : ℂ => (starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹) * u ζ := by
        ext ζ; rw [div_eq_mul_inv]
      rw [hfun]
      exact (Complex.continuous_conj.measurable.mul
        (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).measurable.inv).aestronglyMeasurable.mul
        hu_meas
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
          ‖(starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ‖ₑ
        ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal M * ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹ := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
          have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hM0,
            norm_mul, norm_div, RCLike.norm_conj, div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖ζ‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹ * ‖u ζ‖ ≤
              1 * ‖1 - starRingEnd ℂ ζ * z‖⁻¹ * M := by
            refine mul_le_mul ?_ (hM ζ hζ) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hζ_norm.le (inv_nonneg.mpr (norm_nonneg _))
          linarith
      _ = ENNReal.ofReal M *
            ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹ :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp
              ((continuous_const.sub
                (Complex.continuous_conj.mul continuous_const)).norm.measurable.inv))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (12 * π) :=
          mul_le_mul' le_rfl (lintegral_inv_one_sub_conj_mul_ball_le z)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [← integral_sub hint1 hint2]
  have hae : ∀ᵐ ζ ∂volume, ζ ∈ Metric.ball (0 : ℂ) 1 →
      ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z)) =
        u ζ / (ζ - z) - (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ := by
    have hne : ∀ᵐ ζ ∂volume, ζ ≠ z := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with ζ hζz hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have h1 : 1 - starRingEnd ℂ ζ * z ≠ 0 := by
      intro h
      have hnorm : ‖starRingEnd ℂ ζ * z‖ = 1 := by
        rw [show starRingEnd ℂ ζ * z = 1 from (sub_eq_zero.mp h).symm, norm_one]
      rw [norm_mul, RCLike.norm_conj] at hnorm
      nlinarith [norm_nonneg ζ, norm_nonneg z]
    have h2 : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
    have hnorm_sq : ((‖ζ‖ : ℝ) ^ 2 : ℂ) = ζ * starRingEnd ℂ ζ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hnorm_sq]
    field_simp [h1, h2]
    ring
  exact setIntegral_congr_ae measurableSet_ball hae


/-! ### Section 3: The ∂̄-equation (Part 2) -/

private lemma dbar_eq_zero_of_differentiableAt {w : ℂ → ℂ} {z : ℂ}
    (hw : DifferentiableAt ℂ w z) :
    DifferentiableAt ℝ w z ∧ dbar w z = 0 := by
  have hR : DifferentiableAt ℝ w z := hw.restrictScalars ℝ
  refine ⟨hR, ?_⟩
  unfold dbar
  have h1 : fderiv ℝ w z = (fderiv ℂ w z).restrictScalars ℝ :=
    (hw.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h1]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have hI : fderiv ℂ w z Complex.I = Complex.I * fderiv ℂ w z 1 := by
    calc fderiv ℂ w z Complex.I = fderiv ℂ w z (Complex.I • (1 : ℂ)) := by simp
      _ = Complex.I * fderiv ℂ w z 1 := by rw [map_smul]; rfl
  rw [hI, ← mul_assoc, Complex.I_mul_I]
  ring

private lemma dbar_add {w₁ w₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ w₁ z) (h₂ : DifferentiableAt ℝ w₂ z) :
    dbar (fun ζ => w₁ ζ + w₂ ζ) z = dbar w₁ z + dbar w₂ z := by
  unfold dbar
  rw [fderiv_fun_add h₁ h₂]
  change (2 : ℂ)⁻¹ * ((fderiv ℝ w₁ z 1 + fderiv ℝ w₂ z 1) +
    Complex.I * (fderiv ℝ w₁ z Complex.I + fderiv ℝ w₂ z Complex.I)) = _
  ring

private lemma dbar_sub {w₁ w₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ w₁ z) (h₂ : DifferentiableAt ℝ w₂ z) :
    dbar (fun ζ => w₁ ζ - w₂ ζ) z = dbar w₁ z - dbar w₂ z := by
  unfold dbar
  rw [fderiv_fun_sub h₁ h₂]
  change (2 : ℂ)⁻¹ * ((fderiv ℝ w₁ z 1 - fderiv ℝ w₂ z 1) +
    Complex.I * (fderiv ℝ w₁ z Complex.I - fderiv ℝ w₂ z Complex.I)) = _
  ring

private lemma differentiableAt_bergmanProj_cauchyTransform {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (bergmanProj (cauchyTransform u)) z₀ := by
  have hz₀_norm : ‖z₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₀
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hM 0 (Metric.mem_ball_self zero_lt_one))
  let r : ℝ := (1 - ‖z₀‖) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hball_sub : Metric.ball z₀ r ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
    dsimp only [r] at hz
    linarith
  have heq : bergmanProj (cauchyTransform u) =ᶠ[𝓝 z₀]
      fun z => -(π : ℂ)⁻¹ *
        ∫ ζ in Metric.ball (0 : ℂ) 1, (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    exact bergmanProj_cauchyTransform_eq hu_meas hM (hball_sub hz)
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq)
  refine DifferentiableAt.const_mul ?_ _
  let F : ℂ → ℂ → ℂ := fun z ζ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ
  let F' : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun z ζ =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (((starRingEnd ℂ ζ) ^ 2 / (1 - starRingEnd ℂ ζ * z) ^ 2) * u ζ)
  have hden_lb : ∀ z ∈ Metric.ball z₀ r, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      r ≤ ‖1 - starRingEnd ℂ ζ * z‖ := by
    intro z hz ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_lt : ‖z‖ < 1 - r := by
      have : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
      dsimp only [r] at hz ⊢
      linarith
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ζ * z)
    rw [norm_one, norm_mul, RCLike.norm_conj] at htri
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z _
    have hfun : F z = fun ζ => (starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹) * u ζ := by
      ext ζ; dsimp only [F]; rw [div_eq_mul_inv]
    rw [hfun]
    exact (Complex.continuous_conj.measurable.mul
      (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).measurable.inv).aestronglyMeasurable.mul
      hu_meas
  have hF_int : Integrable (F z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine ⟨hF_meas.self_of_nhds, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖F z₀ ζ‖ₑ
        ≤ ∫⁻ _ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (r⁻¹ * M) := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
          have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
          rw [← ofReal_norm]
          dsimp only [F]
          rw [norm_mul, norm_div, RCLike.norm_conj, div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖1 - starRingEnd ℂ ζ * z₀‖⁻¹ ≤ r⁻¹ :=
            inv_anti₀ hr (hden_lb z₀ (Metric.mem_ball_self hr) ζ hζ)
          have h2 : ‖ζ‖ * ‖1 - starRingEnd ℂ ζ * z₀‖⁻¹ ≤ 1 * r⁻¹ :=
            mul_le_mul hζ_norm.le h1 (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
          rw [one_mul] at h2
          exact mul_le_mul h2 (hM ζ hζ) (norm_nonneg _) (inv_nonneg.mpr hr.le)
      _ = ENNReal.ofReal (r⁻¹ * M) * volume (Metric.ball (0 : ℂ) 1) := setLIntegral_const _ _
      _ < ⊤ := by
          rw [volume_ball_zero_one]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    let G : ℂ → ℂ := fun ζ => ((starRingEnd ℂ ζ) ^ 2 * ((1 - starRingEnd ℂ ζ * z₀) ^ 2)⁻¹) * u ζ
    have hG : AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      (((Complex.continuous_conj.pow 2).measurable).mul
        (((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).pow 2).measurable.inv)).aestronglyMeasurable.mul
        hu_meas
    have hclm : Continuous (fun c : ℂ =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) c) :=
      ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ) |>.continuous
    have hfun : F' z₀ = fun ζ =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (G ζ) := by
      ext ζ; dsimp only [F', G]; rw [div_eq_mul_inv]
    rw [hfun]
    exact hclm.comp_aestronglyMeasurable hG
  have h_bound : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z ζ‖ ≤ (r ^ 2)⁻¹ * M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ z hz
    have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
    dsimp only [F']
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul,
      norm_mul, norm_div, norm_pow, norm_pow, RCLike.norm_conj, div_eq_mul_inv]
    have hden : r ^ 2 ≤ ‖1 - starRingEnd ℂ ζ * z‖ ^ 2 :=
      pow_le_pow_left₀ hr.le (hden_lb z hz ζ hζ) 2
    have hinv : (‖1 - starRingEnd ℂ ζ * z‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hr) hden
    have hsq1 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    have h1 : ‖ζ‖ ^ 2 * (‖1 - starRingEnd ℂ ζ * z‖ ^ 2)⁻¹ ≤ 1 * (r ^ 2)⁻¹ :=
      mul_le_mul hsq1 hinv (inv_nonneg.mpr (sq_nonneg _)) zero_le_one
    rw [one_mul] at h1
    exact mul_le_mul h1 (hM ζ hζ) (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg r))
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    ⟨by simp [volume_ball_zero_one]⟩
  have hbound_int : Integrable (fun _ζ : ℂ => (r ^ 2)⁻¹ * M)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    integrable_const _
  have h_diff : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ∀ z ∈ Metric.ball z₀ r, HasFDerivAt (fun w => F w ζ) (F' z ζ) z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ z hz
    have hden0 : 1 - starRingEnd ℂ ζ * z ≠ 0 := by
      have := hden_lb z hz ζ hζ
      exact norm_pos_iff.mp (lt_of_lt_of_le hr this)
    have hd1 : HasDerivAt (fun w : ℂ => 1 - starRingEnd ℂ ζ * w) (-(starRingEnd ℂ ζ)) z := by
      have h := (hasDerivAt_const z (1 : ℂ)).fun_sub
        ((hasDerivAt_id z).const_mul (starRingEnd ℂ ζ))
      simpa using h
    have hd2 : HasDerivAt (fun w : ℂ => (1 - starRingEnd ℂ ζ * w)⁻¹)
        (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z) ^ 2) z := by
      have h := hd1.fun_inv hden0
      simpa [neg_neg] using h
    have hd3 : HasDerivAt (fun w : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * w)) * u ζ)
        (((starRingEnd ℂ ζ) ^ 2 / (1 - starRingEnd ℂ ζ * z) ^ 2) * u ζ) z := by
      have h := (hd2.const_mul (starRingEnd ℂ ζ)).mul_const (u ζ)
      have hfun : (fun w : ℂ => starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * w)⁻¹ * u ζ) =
          fun w : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * w)) * u ζ := by
        ext w; rw [div_eq_mul_inv]
      rw [hfun] at h
      have hval : starRingEnd ℂ ζ * (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z) ^ 2) * u ζ =
          ((starRingEnd ℂ ζ) ^ 2 / (1 - starRingEnd ℂ ζ * z) ^ 2) * u ζ := by ring
      rwa [hval] at h
    exact hd3.hasFDerivAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ hr) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact hfd.differentiableAt

private lemma dbar_polar_identity (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    ((2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)) / Complex.exp ((θ : ℂ) * Complex.I) =
      (2 : ℂ)⁻¹ * (L (Complex.exp ((θ : ℂ) * Complex.I)) +
        Complex.I * L (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℝ) • (1 : ℂ) + (Real.sin θ : ℝ) • Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.real_smul, Complex.real_smul, mul_one]
  have hie : Complex.I * Complex.exp ((θ : ℂ) * Complex.I) =
      (-Real.sin θ : ℝ) • (1 : ℂ) + (Real.cos θ : ℝ) • Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.real_smul, Complex.real_smul, mul_one, Complex.ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← Complex.exp_neg]
    have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [div_eq_mul_inv, hinv, hie, he, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_neg]
  linear_combination -(2 : ℂ)⁻¹ * (Real.sin θ : ℂ) * L Complex.I * Complex.I_sq

private lemma dbar_cauchyTransform_compactSupport {v : ℂ → ℂ} (hv : ContDiff ℝ 1 v)
    (hsupp : ∀ ζ : ℂ, ζ ∉ Metric.ball (0 : ℂ) 1 → v ζ = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (cauchyTransform v) z₀ ∧ dbar (cauchyTransform v) z₀ = v z₀ := by
  have hz₀_norm : ‖z₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₀
  let δ : ℝ := (1 - ‖z₀‖) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hball_sub : Metric.ball z₀ δ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
    dsimp only [δ] at hz
    linarith
  have htrans : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      cauchyTransform v z = -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, v (z + w) / w := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    unfold cauchyTransform
    congr 1
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hmp := measurePreserving_add_left volume z
    have h := hmp.integral_comp (measurableEmbedding_addLeft z)
      (fun ζ => (Metric.ball (0 : ℂ) 1).indicator (fun ζ => v ζ / (ζ - z)) ζ)
    rw [← h]
    congr 1
    ext w
    by_cases hzw : z + w ∈ Metric.ball (0 : ℂ) 1
    · have hw2 : w ∈ Metric.ball (0 : ℂ) 2 := by
        rw [Metric.mem_ball, dist_zero_right] at hzw ⊢
        calc ‖w‖ = ‖(z + w) - z‖ := by ring_nf
          _ ≤ ‖z + w‖ + ‖z‖ := norm_sub_le _ _
          _ < 1 + 1 := add_lt_add hzw hz
          _ = 2 := by norm_num
      rw [Set.indicator_of_mem hzw, Set.indicator_of_mem hw2, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem hzw]
      by_cases hw2 : w ∈ Metric.ball (0 : ℂ) 2
      · rw [Set.indicator_of_mem hw2, hsupp (z + w) hzw, zero_div]
      · rw [Set.indicator_of_notMem hw2]
  have hcont_v : Continuous v := hv.continuous
  have hcont_fderiv : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
  obtain ⟨Mv, hMv⟩ : ∃ Mv : ℝ, ∀ ζ : ℂ, ‖v ζ‖ ≤ Mv := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_v.continuousOn
    refine ⟨max C 0, fun ζ => ?_⟩
    by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
    · exact le_trans (hC ζ (Metric.ball_subset_closedBall hζ)) (le_max_left _ _)
    · rw [hsupp ζ hζ, norm_zero]
      exact le_max_right _ _
  obtain ⟨Md, hMd⟩ : ∃ Md : ℝ, ∀ ζ : ℂ, ‖fderiv ℝ v ζ‖ ≤ Md := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hcont_fderiv.continuousOn
    refine ⟨max C 0, fun ζ => ?_⟩
    by_cases hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1
    · exact le_trans (hC ζ hζ) (le_max_left _ _)
    · have hopen : IsOpen (Metric.closedBall (0 : ℂ) 1)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : v =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen.mem_nhds hζ] with x hx
        exact hsupp x (fun h => hx (Metric.ball_subset_closedBall h))
      rw [hev.fderiv_eq]; simp
  have hMd0 : 0 ≤ Md := le_trans (norm_nonneg _) (hMd 0)
  have hMv0 : 0 ≤ Mv := le_trans (norm_nonneg _) (hMv 0)
  let F : ℂ → ℂ → ℂ := fun z w => v (z + w) / w
  let F' : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun z w =>
    (ContinuousLinearMap.lsmul ℝ ℂ w⁻¹).comp (fderiv ℝ v (z + w))
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Metric.ball (0 : ℂ) 2)) := by
    filter_upwards with z
    have hfun : F z = fun w => v (z + w) * w⁻¹ := by ext w; dsimp only [F]; rw [div_eq_mul_inv]
    rw [hfun]
    exact ((hcont_v.comp (continuous_const.add continuous_id)).measurable.mul
      measurable_id.inv).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Metric.ball (0 : ℂ) 2)) := by
    refine ⟨hF_meas.self_of_nhds, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ w in Metric.ball (0 : ℂ) 2, ‖F z₀ w‖ₑ
        ≤ ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal Mv * ENNReal.ofReal ‖w‖⁻¹ := by
          refine setLIntegral_mono' measurableSet_ball fun w _ => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hMv0]
          dsimp only [F]
          rw [norm_div, div_eq_mul_inv]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hMv (z₀ + w)) (inv_nonneg.mpr (norm_nonneg w)))
      _ = ENNReal.ofReal Mv * ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖w‖⁻¹ :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv)
      _ = ENNReal.ofReal Mv * ENNReal.ofReal (2 * π * 2) := by
          rw [lintegral_inv_norm_ball (by norm_num)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Metric.ball (0 : ℂ) 2)) := by
    have hcomp_cont : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂
    have h1 : Measurable (fun w : ℂ => ContinuousLinearMap.lsmul ℝ ℂ w⁻¹) :=
      (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)).continuous.measurable.comp measurable_id.inv
    have h2 : Measurable (fun w : ℂ => fderiv ℝ v (z₀ + w)) :=
      (hcont_fderiv.comp (continuous_const.add continuous_id)).measurable
    exact (hcomp_cont.measurable.comp (h1.prodMk h2)).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : ℂ) 2)),
      ∀ z ∈ Metric.ball z₀ δ, ‖F' z w‖ ≤ Md * ‖w‖⁻¹ := by
    filter_upwards with w z _
    dsimp only [F']
    calc ‖(ContinuousLinearMap.lsmul ℝ ℂ w⁻¹).comp (fderiv ℝ v (z + w))‖
        ≤ ‖ContinuousLinearMap.lsmul ℝ ℂ w⁻¹‖ * ‖fderiv ℝ v (z + w)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖w⁻¹‖ * Md := by
          refine mul_le_mul ?_ (hMd (z + w)) (norm_nonneg _) (norm_nonneg _)
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by simp
      _ = Md * ‖w‖⁻¹ := by rw [norm_inv, mul_comm]
  have hbound_int : Integrable (fun w : ℂ => Md * ‖w‖⁻¹)
      (volume.restrict (Metric.ball (0 : ℂ) 2)) := by
    refine ⟨(measurable_const.mul continuous_norm.measurable.inv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hfun : (fun w : ℂ => ‖Md * ‖w‖⁻¹‖ₑ) =
        fun w : ℂ => ENNReal.ofReal Md * ENNReal.ofReal ‖w‖⁻¹ := by
      ext w
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hMd0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hm : Measurable (fun w : ℂ => ENNReal.ofReal ‖w‖⁻¹) :=
      ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv
    rw [hfun, lintegral_const_mul (ENNReal.ofReal Md) hm,
      lintegral_inv_norm_ball (by norm_num)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h_diff : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : ℂ) 2)),
      ∀ z ∈ Metric.ball z₀ δ, HasFDerivAt (fun x => F x w) (F' z w) z := by
    filter_upwards with w z _
    have hv_diff : HasFDerivAt (fun x : ℂ => v (x + w)) (fderiv ℝ v (z + w)) z := by
      have h1 : HasFDerivAt v (fderiv ℝ v (z + w)) (z + w) :=
        (hv.differentiable one_ne_zero (z + w)).hasFDerivAt
      have h2 : HasFDerivAt (fun x : ℂ => x + w) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).add_const w
      have h3 := h1.comp z h2
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3
    have hfun : (fun x : ℂ => F x w) = fun x : ℂ => (ContinuousLinearMap.lsmul ℝ ℂ w⁻¹) (v (x + w)) := by
      ext x; dsimp only [F]; simp [div_eq_mul_inv, mul_comm]
    rw [hfun]
    exact (ContinuousLinearMap.lsmul ℝ ℂ w⁻¹).hasFDerivAt.comp z hv_diff
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have heq_nhds : cauchyTransform v =ᶠ[𝓝 z₀]
      fun z => -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, F z w := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    exact htrans z (hball_sub hz)
  have hfd_ct : HasFDerivAt (cauchyTransform v)
      ((ContinuousLinearMap.lsmul ℝ ℂ (-(π : ℂ)⁻¹)).comp
        (∫ w in Metric.ball (0 : ℂ) 2, F' z₀ w)) z₀ := by
    have h1 := ((ContinuousLinearMap.lsmul ℝ ℂ (-(π : ℂ)⁻¹)).hasFDerivAt.comp z₀ hfd_int)
    have hfun : (⇑(ContinuousLinearMap.lsmul ℝ ℂ (-(π : ℂ)⁻¹)) ∘
        fun z => ∫ w in Metric.ball (0 : ℂ) 2, F z w) =
        fun z => -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, F z w := by
      ext z; simp
    rw [hfun] at h1
    exact h1.congr_of_eventuallyEq heq_nhds
  refine ⟨hfd_ct.differentiableAt, ?_⟩
  -- Compute dbar (cauchyTransform v) z₀
  have hF'_int : Integrable (F' z₀) (volume.restrict (Metric.ball (0 : ℂ) 2)) :=
    hbound_int.mono' hF'_meas (by
      filter_upwards [h_bound] with w hw
      exact hw z₀ (Metric.mem_ball_self hδ))
  have hdbar_eq : dbar (cauchyTransform v) z₀ =
      -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, dbar v (z₀ + w) / w := by
    unfold dbar
    rw [hfd_ct.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hF'_int 1,
      ContinuousLinearMap.integral_apply hF'_int Complex.I]
    have hI_int : Integrable (fun w : ℂ => F' z₀ w Complex.I)
        (volume.restrict (Metric.ball (0 : ℂ) 2)) :=
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hF'_int)
    have h1_int : Integrable (fun w : ℂ => F' z₀ w 1)
        (volume.restrict (Metric.ball (0 : ℂ) 2)) :=
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hF'_int)
    have hleft : (2 : ℂ)⁻¹ * ((-(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, F' z₀ w 1) +
        Complex.I * (-(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, F' z₀ w Complex.I)) =
        -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2,
          (2 : ℂ)⁻¹ * (F' z₀ w 1 + Complex.I * F' z₀ w Complex.I) := by
      rw [integral_const_mul (2 : ℂ)⁻¹, integral_add h1_int (hI_int.const_mul Complex.I),
        integral_const_mul Complex.I]
      ring
    calc (2 : ℂ)⁻¹ * ((-(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, F' z₀ w 1) +
          Complex.I * (-(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2, F' z₀ w Complex.I))
        = -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2,
            (2 : ℂ)⁻¹ * (F' z₀ w 1 + Complex.I * F' z₀ w Complex.I) := hleft
      _ = -(π : ℂ)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 2,
            (2 : ℂ)⁻¹ * (fderiv ℝ v (z₀ + w) 1 + Complex.I * fderiv ℝ v (z₀ + w) Complex.I) / w := by
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
          dsimp only [F']
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rw [div_eq_mul_inv]; ring
  rw [hdbar_eq, integral_ball_polar]
  -- Evaluate the polar integral by cutting off r ≥ ε = (n + 2)⁻¹ and letting n → ∞
  let P : ℝ × ℝ → ℂ := fun p => p.1 • (dbar v (z₀ + Complex.polarCoord.symm p) / Complex.polarCoord.symm p)
  have hP_int : IntegrableOn P (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π) volume := by
    have hdbar_cont : Continuous (fun ζ : ℂ => dbar v ζ) := by
      unfold dbar
      exact continuous_const.mul
        ((hcont_fderiv.clm_apply continuous_const).add
          (continuous_const.mul (hcont_fderiv.clm_apply continuous_const)))
    have hmeas : AEStronglyMeasurable P (volume.restrict (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π)) := by
      have hfun : P = fun p : ℝ × ℝ =>
          p.1 • (dbar v (z₀ + Complex.polarCoord.symm p) * (Complex.polarCoord.symm p)⁻¹) := by
        ext p; dsimp only [P]; rw [div_eq_mul_inv]
      rw [hfun]
      exact (continuous_fst.measurable.smul
        ((hdbar_cont.comp (continuous_const.add continuous_complex_polarCoord_symm)).measurable.mul
          continuous_complex_polarCoord_symm.measurable.inv)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hbound_P : ∀ p ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π, ‖P p‖ₑ ≤ ENNReal.ofReal Md := by
      intro ⟨r, θ⟩ hp
      rw [← ofReal_norm]
      dsimp only [P]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1, norm_div, Complex.norm_polarCoord_symm,
        abs_of_pos hp.1.1]
      dsimp only
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.1.1.ne']
      refine ENNReal.ofReal_le_ofReal ?_
      unfold dbar
      have h1 : ‖fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) 1‖ ≤ Md := by
        simpa using (fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))).le_opNorm 1 |>.trans
          (by simpa using hMd (z₀ + Complex.polarCoord.symm (r, θ)))
      have h2 : ‖fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) Complex.I‖ ≤ Md := by
        simpa using (fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))).le_opNorm Complex.I |>.trans
          (by simpa using hMd (z₀ + Complex.polarCoord.symm (r, θ)))
      calc ‖(2 : ℂ)⁻¹ * (fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) 1 +
              Complex.I * fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) Complex.I)‖
          = (2 : ℝ)⁻¹ * ‖fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) 1 +
              Complex.I * fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) Complex.I‖ := by
            rw [norm_mul, norm_inv, Complex.norm_ofNat]
        _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) 1‖ +
              ‖Complex.I * fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ)) Complex.I‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (Md + Md) := by
            rw [norm_mul, Complex.norm_I, one_mul]; gcongr
        _ = Md := by ring
    calc ∫⁻ p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π, ‖P p‖ₑ
        ≤ ∫⁻ _p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π, ENNReal.ofReal Md :=
          setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) hbound_P
      _ = ENNReal.ofReal Md * volume (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π) := setLIntegral_const _ _
      _ < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  -- For each ε ∈ (0, 2), compute ∫_{r ∈ (ε, 2)} ∫_{θ ∈ (-π, π)} P (r, θ)
  have hcut : ∀ ε : ℝ, 0 < ε → ε < 2 →
      ∫ p in Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π, P p =
        -(2 : ℂ)⁻¹ * ∫ θ in Set.Ioo (-π) π, v (z₀ + Complex.polarCoord.symm (ε, θ)) := by
    intro ε hε0 hε2
    have hP_eq : ∀ p ∈ Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π,
        P p = (2 : ℂ)⁻¹ * (fderiv ℝ v (z₀ + Complex.polarCoord.symm p)
            (Complex.exp ((p.2 : ℂ) * Complex.I)) +
          Complex.I * ((p.1 : ℂ)⁻¹ * fderiv ℝ v (z₀ + Complex.polarCoord.symm p)
            (Complex.I * Complex.polarCoord.symm p))) := by
      intro ⟨r, θ⟩ hp
      have hr0 : 0 < r := lt_trans hε0 hp.1.1
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      dsimp only [P, dbar]
      rw [Complex.real_smul, polarCoord_symm_eq_mul_exp (r, θ)]
      dsimp only
      rw [show (r : ℂ) * ((2 : ℂ)⁻¹ * (fderiv ℝ v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 +
            Complex.I * fderiv ℝ v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) Complex.I) /
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ((2 : ℂ)⁻¹ * (fderiv ℝ v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 +
            Complex.I * fderiv ℝ v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) Complex.I)) /
            Complex.exp ((θ : ℂ) * Complex.I) by field_simp [hrC]]
      rw [dbar_polar_identity]
      have hsmul : Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          r • (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [Complex.real_smul]; ring
      rw [hsmul, map_smul, Complex.real_smul]
      congr 1
      congr 1
      field_simp [hrC]
    have hsub_cut : Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π ⊆ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π :=
      Set.prod_mono (Set.Ioo_subset_Ioo hε0.le le_rfl) Set.Subset.rfl
    let Q₁ : ℝ × ℝ → ℂ := fun p =>
      (2 : ℂ)⁻¹ * fderiv ℝ v (z₀ + Complex.polarCoord.symm p) (Complex.exp ((p.2 : ℂ) * Complex.I))
    let Q₂ : ℝ × ℝ → ℂ := fun p =>
      (2 : ℂ)⁻¹ * (Complex.I * ((p.1 : ℂ)⁻¹ *
        fderiv ℝ v (z₀ + Complex.polarCoord.symm p) (Complex.I * Complex.polarCoord.symm p)))
    have hQ₁_int : IntegrableOn Q₁ (Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π) volume := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_ |>.mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      refine (continuous_const.mul ((hcont_fderiv.comp
        (continuous_const.add continuous_complex_polarCoord_symm)).clm_apply
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const)))).continuousOn
    have hQ₂_int : IntegrableOn Q₂ (Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π) volume := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_ |>.mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      have hinv : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)⁻¹) (Set.Icc ε 2 ×ˢ Set.Icc (-π) π) := by
        refine (Complex.continuous_ofReal.comp continuous_fst).continuousOn.inv₀ fun p hp => ?_
        exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε0 hp.1.1).ne'
      refine continuousOn_const.mul (continuousOn_const.mul (hinv.mul ?_))
      exact ((hcont_fderiv.comp
        (continuous_const.add continuous_complex_polarCoord_symm)).clm_apply
        (continuous_const.mul continuous_complex_polarCoord_symm)).continuousOn
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => by
      rw [hP_eq p hp, mul_add])]
    rw [integral_add hQ₁_int hQ₂_int]
    -- Show ∫ Q₂ = 0 by integrating over θ first
    have hQ₂_zero : ∫ p in Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π, Q₂ p = 0 := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hQ₂_int]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hfun : (fun θ : ℝ => Q₂ (r, θ)) = fun θ : ℝ =>
          ((2 : ℂ)⁻¹ * Complex.I * (r : ℂ)⁻¹) *
            fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))
              (Complex.I * Complex.polarCoord.symm (r, θ)) := by
        ext θ; dsimp only [Q₂]; ring
      rw [hfun, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-π : ℝ) ≤ π)]
      have hd : ∀ θ ∈ Set.uIcc (-π) π,
          HasDerivAt (fun t : ℝ => v (z₀ + Complex.polarCoord.symm (r, t)))
            (fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))
              (Complex.I * Complex.polarCoord.symm (r, θ))) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t : ℝ => z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
          have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
            have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
            simpa using this
          simpa using (hexp.const_mul (r : ℂ)).const_add z₀
        have h1' : HasDerivAt (fun t : ℝ => z₀ + Complex.polarCoord.symm (r, t))
            (Complex.I * Complex.polarCoord.symm (r, θ)) θ := by
          have hfn : (fun t : ℝ => z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
              fun t : ℝ => z₀ + Complex.polarCoord.symm (r, t) := by
            ext t; rw [polarCoord_symm_eq_mul_exp]
          rw [hfn] at h1
          have hval : (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) =
              Complex.I * Complex.polarCoord.symm (r, θ) := by
            rw [polarCoord_symm_eq_mul_exp]; ring
          rwa [hval] at h1
        exact (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ h1'
      have hint_θ : IntervalIntegrable
          (fun θ : ℝ => fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))
            (Complex.I * Complex.polarCoord.symm (r, θ))) volume (-π) π :=
        ((hcont_fderiv.comp (continuous_const.add
          (continuous_complex_polarCoord_symm.comp (continuous_const.prodMk continuous_id)))).clm_apply
          (continuous_const.mul
            (continuous_complex_polarCoord_symm.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_θ]
      have hper : Complex.polarCoord.symm (r, π) = Complex.polarCoord.symm (r, -π) := by
        simp [Complex.polarCoord_symm_apply]
      rw [hper, sub_self, mul_zero]
    -- Show ∫ Q₁ = -(1/2) ∫ v(z₀ + ε e^{iθ}) by integrating over r first
    have hQ₁_val : ∫ p in Set.Ioo ε 2 ×ˢ Set.Ioo (-π) π, Q₁ p =
        -(2 : ℂ)⁻¹ * ∫ θ in Set.Ioo (-π) π, v (z₀ + Complex.polarCoord.symm (ε, θ)) := by
      have hQ₁_prod : Integrable Q₁ ((volume.restrict (Set.Ioo ε 2)).prod (volume.restrict (Set.Ioo (-π) π))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hQ₁_prod]
      have hinner : ∀ θ : ℝ, ∫ r in Set.Ioo ε 2, Q₁ (r, θ) =
          -(2 : ℂ)⁻¹ * v (z₀ + Complex.polarCoord.symm (ε, θ)) := by
        intro θ
        dsimp only [Q₁]
        rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hε2.le]
        have hd : ∀ r ∈ Set.uIcc ε 2,
            HasDerivAt (fun t : ℝ => v (z₀ + Complex.polarCoord.symm (t, θ)))
              (fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))
                (Complex.exp ((θ : ℂ) * Complex.I))) r := by
          intro r _
          have h1 : HasDerivAt (fun t : ℝ => z₀ + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I)) r := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
              (Complex.exp ((θ : ℂ) * Complex.I))).const_add z₀
          have hfn : (fun t : ℝ => z₀ + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
              fun t : ℝ => z₀ + Complex.polarCoord.symm (t, θ) := by
            ext t; rw [polarCoord_symm_eq_mul_exp]
          rw [hfn] at h1
          exact (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r h1
        have hint_r : IntervalIntegrable
            (fun r : ℝ => fderiv ℝ v (z₀ + Complex.polarCoord.symm (r, θ))
              (Complex.exp ((θ : ℂ) * Complex.I))) volume ε 2 :=
          ((hcont_fderiv.comp (continuous_const.add
            (continuous_complex_polarCoord_symm.comp
              (continuous_id.prodMk continuous_const)))).clm_apply continuous_const).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_r]
        have hv2 : v (z₀ + Complex.polarCoord.symm (2, θ)) = 0 := by
          apply hsupp
          rw [Metric.mem_ball, dist_zero_right, not_lt]
          have hnorm2 : ‖Complex.polarCoord.symm (2, θ)‖ = 2 := by
            rw [Complex.norm_polarCoord_symm]; norm_num
          have htri := norm_sub_norm_le (Complex.polarCoord.symm (2, θ)) (-z₀)
          rw [sub_neg_eq_add, add_comm, norm_neg, hnorm2] at htri
          linarith
        rw [hv2, zero_sub]
        ring
      simp_rw [hinner]
      rw [integral_const_mul]
    rw [hQ₁_val, hQ₂_zero, add_zero]
  -- Pass ε_n = (n + 2)⁻¹ → 0 using dominated convergence on both sides
  let εs : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εs n := fun n => inv_pos.mpr (by positivity)
  have hε_lt2 : ∀ n : ℕ, εs n < 2 := fun n => by
    dsimp only [εs]
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [inv_lt_one_of_one_lt₀ h1]
  have hε_tendsto : Filter.Tendsto εs Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hLHS_tendsto : Filter.Tendsto
      (fun n : ℕ => ∫ p in Set.Ioo (εs n) 2 ×ˢ Set.Ioo (-π) π, P p)
      Filter.atTop (𝓝 (∫ p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π, P p)) := by
    have hrewrite : ∀ n : ℕ, ∫ p in Set.Ioo (εs n) 2 ×ˢ Set.Ioo (-π) π, P p =
        ∫ p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-π) π,
          (Set.Ioo (εs n) 2 ×ˢ Set.Ioo (-π) π).indicator P p := by
      intro n
      rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
        Set.inter_eq_left.mpr (Set.prod_mono (Set.Ioo_subset_Ioo (hε_pos n).le le_rfl) Set.Subset.rfl)]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖P p‖) ?_ hP_int.norm ?_ ?_
    · intro n
      exact hP_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod measurableSet_Ioo)
    · intro n
      filter_upwards with p
      by_cases hp : p ∈ Set.Ioo (εs n) 2 ×ˢ Set.Ioo (-π) π
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨r, θ⟩ hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε_tendsto.eventually (Iio_mem_nhds hp.1.1)] with n hn
      rw [Set.indicator_of_mem (show (r, θ) ∈ Set.Ioo (εs n) 2 ×ˢ Set.Ioo (-π) π from
        ⟨⟨hn, hp.1.2⟩, hp.2⟩)]
  have hRHS_tendsto : Filter.Tendsto
      (fun n : ℕ => -(2 : ℂ)⁻¹ * ∫ θ in Set.Ioo (-π) π, v (z₀ + Complex.polarCoord.symm (εs n, θ)))
      Filter.atTop (𝓝 (-(π : ℂ) * v z₀)) := by
    have hinner_tendsto : Filter.Tendsto
        (fun n : ℕ => ∫ θ in Set.Ioo (-π) π, v (z₀ + Complex.polarCoord.symm (εs n, θ)))
        Filter.atTop (𝓝 (∫ _θ in Set.Ioo (-π) π, v z₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => Mv) ?_ (integrable_const Mv) ?_ ?_
      · intro n
        exact (hcont_v.comp (continuous_const.add
          (continuous_complex_polarCoord_symm.comp
            (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
      · intro n; filter_upwards with θ; exact hMv _
      · filter_upwards with θ
        have harg : Filter.Tendsto (fun n : ℕ => z₀ + Complex.polarCoord.symm (εs n, θ))
            Filter.atTop (𝓝 z₀) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (εs n, θ)) Filter.atTop (𝓝 (0, θ)) :=
            hε_tendsto.prodMk_nhds tendsto_const_nhds
          have h2 : Filter.Tendsto (fun n : ℕ => z₀ + Complex.polarCoord.symm (εs n, θ))
              Filter.atTop (𝓝 (z₀ + Complex.polarCoord.symm (0, θ))) :=
            tendsto_const_nhds.add (continuous_complex_polarCoord_symm.continuousAt.tendsto.comp h1)
          rw [show Complex.polarCoord.symm (0, θ) = 0 by simp [Complex.polarCoord_symm_apply], add_zero] at h2
          exact h2
        exact hcont_v.continuousAt.tendsto.comp harg
    have hconst_int : ∫ _θ in Set.Ioo (-π) π, v z₀ = (2 * π : ℂ) * v z₀ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      push_cast; ring
    rw [hconst_int] at hinner_tendsto
    have hmul := hinner_tendsto.const_mul (-(2 : ℂ)⁻¹)
    have hval : -(2 : ℂ)⁻¹ * ((2 * π : ℂ) * v z₀) = -(π : ℂ) * v z₀ := by ring
    rwa [hval] at hmul
  have heq_seq : (fun n : ℕ => ∫ p in Set.Ioo (εs n) 2 ×ˢ Set.Ioo (-π) π, P p) =
      fun n : ℕ => -(2 : ℂ)⁻¹ * ∫ θ in Set.Ioo (-π) π, v (z₀ + Complex.polarCoord.symm (εs n, θ)) := by
    ext n; exact hcut (εs n) (hε_pos n) (hε_lt2 n)
  rw [heq_seq] at hLHS_tendsto
  have hval := tendsto_nhds_unique hLHS_tendsto hRHS_tendsto
  rw [hval]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma differentiableAt_cauchyTransform_of_zero_on_ball {v : ℂ → ℂ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖v ζ‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) (hv_zero : ∀ ζ ∈ Metric.ball z₀ r, v ζ = 0) :
    DifferentiableAt ℂ (cauchyTransform v) z₀ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (v 0)) (hM 0 (Metric.mem_ball_self zero_lt_one))
  unfold cauchyTransform
  refine DifferentiableAt.const_mul ?_ _
  let G : ℂ → ℂ → ℂ := fun z ζ => v ζ / (ζ - z)
  let G' : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun z ζ =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (v ζ / (ζ - z) ^ 2)
  have hG_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (G z) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    filter_upwards with z
    have hfun : G z = fun ζ => v ζ * (ζ - z)⁻¹ := by ext ζ; dsimp only [G]; rw [div_eq_mul_inv]
    rw [hfun]
    exact hv_meas.mul (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
  have hG_int : Integrable (G z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine ⟨hG_meas.self_of_nhds, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖G z₀ ζ‖ₑ
        ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal M * ENNReal.ofReal ‖ζ - z₀‖⁻¹ := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hM0]
          dsimp only [G]; rw [norm_div, div_eq_mul_inv]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hM ζ hζ) (inv_nonneg.mpr (norm_nonneg _)))
      _ = ENNReal.ofReal M * ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z₀‖⁻¹ :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp
              ((continuous_id.sub continuous_const).norm.measurable.inv))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (4 * π) :=
          mul_le_mul' le_rfl (lintegral_inv_sub_ball_le hz₀)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hG'_meas : AEStronglyMeasurable (G' z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    have h1 : AEStronglyMeasurable (fun ζ : ℂ => v ζ * ((ζ - z₀) ^ 2)⁻¹)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      hv_meas.mul (((continuous_id.sub continuous_const).pow 2).measurable.inv.aestronglyMeasurable)
    have hclm : Continuous (fun c : ℂ =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) c) :=
      (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ)).continuous
    have hfun : G' z₀ = fun ζ =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (v ζ * ((ζ - z₀) ^ 2)⁻¹) := by
      ext ζ; dsimp only [G']; rw [div_eq_mul_inv]
    rw [hfun]
    exact hclm.comp_aestronglyMeasurable h1
  have h_bound : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ∀ z ∈ Metric.ball z₀ (r / 2), ‖G' z ζ‖ ≤ M / (r / 2) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ z hz
    dsimp only [G']
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul,
      norm_div, norm_pow]
    by_cases hζr : ζ ∈ Metric.ball z₀ r
    · rw [hv_zero ζ hζr, norm_zero, zero_div]
      positivity
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hζr
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hdist : r / 2 ≤ ‖ζ - z‖ := by
        have htri : ‖ζ - z₀‖ ≤ ‖ζ - z‖ + ‖z - z₀‖ := by
          have := norm_add_le (ζ - z) (z - z₀)
          simpa [sub_add_sub_cancel] using this
        linarith
      have hsq : (r / 2) ^ 2 ≤ ‖ζ - z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
      exact div_le_div₀ hM0 (hM ζ hζ) (by positivity) hsq
  have h_diff : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ∀ z ∈ Metric.ball z₀ (r / 2), HasFDerivAt (fun w => G w ζ) (G' z ζ) z := by
    filter_upwards with ζ z hz
    by_cases hζr : ζ ∈ Metric.ball z₀ r
    · have hzero : (fun w => G w ζ) = fun _ => 0 := by
        ext w; dsimp only [G]; rw [hv_zero ζ hζr, zero_div]
      have hzero' : G' z ζ = 0 := by
        dsimp only [G']; rw [hv_zero ζ hζr, zero_div, ContinuousLinearMap.smulRight_zero]
      rw [hzero, hzero']
      exact hasFDerivAt_const 0 z
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hζr
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hne : ζ - z ≠ 0 := by
        have htri : ‖ζ - z₀‖ ≤ ‖ζ - z‖ + ‖z - z₀‖ := by
          have := norm_add_le (ζ - z) (z - z₀)
          simpa [sub_add_sub_cancel] using this
        exact norm_pos_iff.mp (by linarith)
      have hd1 : HasDerivAt (fun w : ℂ => ζ - w) (-1) z := by
        simpa using (hasDerivAt_const z ζ).fun_sub (hasDerivAt_id z)
      have hd2 : HasDerivAt (fun w : ℂ => (ζ - w)⁻¹) (1 / (ζ - z) ^ 2) z := by
        have h := hd1.fun_inv hne
        simpa using h
      have hd3 : HasDerivAt (fun w : ℂ => v ζ / (ζ - w)) (v ζ / (ζ - z) ^ 2) z := by
        have h := hd2.const_mul (v ζ)
        have hfun : (fun w : ℂ => v ζ * (ζ - w)⁻¹) = fun w : ℂ => v ζ / (ζ - w) := by
          ext w; rw [div_eq_mul_inv]
        rw [hfun] at h
        have hval : v ζ * (1 / (ζ - z) ^ 2) = v ζ / (ζ - z) ^ 2 := by ring
        rwa [hval] at h
      exact hd3.hasFDerivAt
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    ⟨by simp [volume_ball_zero_one]⟩
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ (half_pos hr)) hG_meas hG_int hG'_meas h_bound
    (integrable_const _) h_diff
  exact hfd.differentiableAt

private lemma integrableOn_div_sub_of_bounded {v : ℂ → ℂ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖v ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun ζ : ℂ => v ζ / (ζ - z)) (Metric.ball (0 : ℂ) 1) volume := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (v 0)) (hM 0 (Metric.mem_ball_self zero_lt_one))
  have hm : AEStronglyMeasurable (fun ζ : ℂ => v ζ / (ζ - z))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    have hfun : (fun ζ : ℂ => v ζ / (ζ - z)) = fun ζ => v ζ * (ζ - z)⁻¹ := by
      ext ζ; rw [div_eq_mul_inv]
    rw [hfun]
    exact hv_meas.mul (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖v ζ / (ζ - z)‖ₑ
      ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal M * ENNReal.ofReal ‖ζ - z‖⁻¹ := by
        refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hM0, norm_div, div_eq_mul_inv]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hM ζ hζ) (inv_nonneg.mpr (norm_nonneg _)))
    _ = ENNReal.ofReal M * ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹ :=
        lintegral_const_mul _
          (ENNReal.measurable_ofReal.comp
            ((continuous_id.sub continuous_const).norm.measurable.inv))
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (4 * π) :=
        mul_le_mul' le_rfl (lintegral_inv_sub_ball_le hz)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma dbar_canonicalSol {u : ℂ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (canonicalSol u) z₀ ∧ dbar (canonicalSol u) z₀ = u z₀ := by
  have hz₀_norm : ‖z₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₀
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hu_c1.continuousOn.aestronglyMeasurable measurableSet_ball
  let r : ℝ := (1 - ‖z₀‖) / 4
  have hr : 0 < r := by dsimp only [r]; linarith
  let φ : ContDiffBump z₀ := ⟨r, 2 * r, hr, by linarith⟩
  have hball_2r : Metric.closedBall z₀ (2 * r) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    have : ‖ζ‖ ≤ ‖z₀‖ + ‖ζ - z₀‖ := norm_le_insert' ζ z₀
    dsimp only [r] at hζ
    linarith
  let v₁ : ℂ → ℂ := fun ζ => (φ ζ : ℂ) * u ζ
  let v₂ : ℂ → ℂ := fun ζ => (1 - (φ ζ : ℂ)) * u ζ
  have hv₁_supp : ∀ ζ : ℂ, ζ ∉ Metric.ball (0 : ℂ) 1 → v₁ ζ = 0 := by
    intro ζ hζ
    have hnot : ζ ∉ Metric.ball z₀ (2 * r) := fun h => hζ (hball_2r (Metric.ball_subset_closedBall h))
    have hφ0 : φ ζ = 0 := by
      by_contra hne
      have : ζ ∈ Function.support φ := hne
      rw [φ.support_eq] at this
      exact hnot this
    simp [v₁, hφ0]
  have hv₁_c1 : ContDiff ℝ 1 v₁ := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
    · have hφ_c1 : ContDiffAt ℝ 1 (fun x : ℂ => (φ x : ℂ)) ζ :=
        (Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := (1 : ℕ∞)))).contDiffAt
      have hu_c1' : ContDiffAt ℝ 1 u ζ := hu_c1.contDiffAt (Metric.isOpen_ball.mem_nhds hζ)
      exact hφ_c1.mul hu_c1'
    · have hopen : IsOpen (Metric.closedBall z₀ (2 * r))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hmem : ζ ∈ (Metric.closedBall z₀ (2 * r))ᶜ := fun h => hζ (hball_2r h)
      have hev : v₁ =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen.mem_nhds hmem] with x hx
        have hφ0 : φ x = 0 := by
          by_contra hne
          have hsup : x ∈ Function.support φ := hne
          rw [φ.support_eq] at hsup
          exact hx (Metric.ball_subset_closedBall hsup)
        simp [v₁, hφ0]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  have hv₁_z₀ : v₁ z₀ = u z₀ := by
    have hφ1 : φ z₀ = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)
    simp [v₁, hφ1]
  have hd1 := dbar_cauchyTransform_compactSupport hv₁_c1 hv₁_supp hz₀
  have hv₁_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖v₁ ζ‖ ≤ M := by
    intro ζ hζ
    dsimp only [v₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
    calc φ ζ * ‖u ζ‖ ≤ 1 * M := mul_le_mul φ.le_one (hM ζ hζ) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hv₂_zero_ball : ∀ ζ ∈ Metric.ball z₀ r, v₂ ζ = 0 := by
    intro ζ hζ
    have hφ1 : φ ζ = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ)
    simp [v₂, hφ1]
  have hv₂_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖v₂ ζ‖ ≤ M := by
    intro ζ hζ
    dsimp only [v₂]
    have h1 : ‖(1 - (φ ζ : ℂ))‖ ≤ 1 := by
      have : (1 - (φ ζ : ℂ)) = ((1 - φ ζ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr φ.le_one)]
      linarith [φ.nonneg (x := ζ)]
    rw [norm_mul]
    calc ‖1 - (φ ζ : ℂ)‖ * ‖u ζ‖ ≤ 1 * M := mul_le_mul h1 (hM ζ hζ) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hv₂_meas : AEStronglyMeasurable v₂ (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp φ.continuous)).aestronglyMeasurable.mul
      hu_meas
  have hd2_C : DifferentiableAt ℂ (cauchyTransform v₂) z₀ :=
    differentiableAt_cauchyTransform_of_zero_on_ball hv₂_meas hv₂_bound hz₀ hr hv₂_zero_ball
  have hd2 := dbar_eq_zero_of_differentiableAt hd2_C
  have hct_split : cauchyTransform u =ᶠ[𝓝 z₀] fun z => cauchyTransform v₁ z + cauchyTransform v₂ z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀] with z hz
    unfold cauchyTransform
    rw [← mul_add]
    congr 1
    have hint_v1 := integrableOn_div_sub_of_bounded hv₁_c1.continuous.aestronglyMeasurable hv₁_bound hz
    have hint_v2 := integrableOn_div_sub_of_bounded hv₂_meas hv₂_bound hz
    rw [← integral_add hint_v1 hint_v2]
    refine setIntegral_congr_fun measurableSet_ball fun ζ _ => ?_
    dsimp only [v₁, v₂]
    ring
  have hbp := dbar_eq_zero_of_differentiableAt
    (differentiableAt_bergmanProj_cauchyTransform hu_meas hM hz₀)
  have hcan_eq : canonicalSol u =ᶠ[𝓝 z₀]
      fun z => (cauchyTransform v₁ z + cauchyTransform v₂ z) - bergmanProj (cauchyTransform u) z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀, hct_split] with z hz hsplit
    rw [canonicalSol_eq_sub_bergmanProj hu_meas hM hz, hsplit]
  have hdiff_rhs : DifferentiableAt ℝ
      (fun z => (cauchyTransform v₁ z + cauchyTransform v₂ z) - bergmanProj (cauchyTransform u) z)
      z₀ := (hd1.1.add hd2.1).sub hbp.1
  refine ⟨hdiff_rhs.congr_of_eventuallyEq hcan_eq, ?_⟩
  have hfderiv_eq : fderiv ℝ (canonicalSol u) z₀ =
      fderiv ℝ (fun z => (cauchyTransform v₁ z + cauchyTransform v₂ z) -
        bergmanProj (cauchyTransform u) z) z₀ := hcan_eq.fderiv_eq
  have hdbar_congr : dbar (canonicalSol u) z₀ =
      dbar (fun z => (cauchyTransform v₁ z + cauchyTransform v₂ z) -
        bergmanProj (cauchyTransform u) z) z₀ := by
    unfold dbar; rw [hfderiv_eq]
  rw [hdbar_congr,
    dbar_sub (w₁ := fun z => cauchyTransform v₁ z + cauchyTransform v₂ z) (hd1.1.add hd2.1) hbp.1,
    dbar_add hd1.1 hd2.1, hd1.2, hd2.2, hbp.2, hv₁_z₀, add_zero, sub_zero]

/-! ### Section 4: Orthogonality to the Bergman space ℋ(𝔻) (Part 3) -/

private lemma holo_power_series_on_disk {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) :
    ∃ a : ℕ → ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ => a n * z ^ n) (h z)) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖a n‖ * r ^ n)) := by
  let R0 : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hR0_pos : (0 : ℝ≥0) < R0 := by change (0 : ℝ) < 1 / 2; norm_num
  have hsub0 : Metric.closedBall (0 : ℂ) R0 ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have : (R0 : ℝ) = 1 / 2 := rfl
    linarith
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries h 0 R0
  have hp0 : HasFPowerSeriesOnBall h p 0 R0 := (hh.mono hsub0).hasFPowerSeriesOnBall hR0_pos
  have hp_all : ∀ R : ℝ≥0, 0 < R → (R : ℝ) < 1 → HasFPowerSeriesOnBall h p 0 R := by
    intro R hR_pos hR_lt
    have hsubR : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      linarith
    have hpR := (hh.mono hsubR).hasFPowerSeriesOnBall hR_pos
    have hpeq : cauchyPowerSeries h 0 R = p :=
      hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp0.hasFPowerSeriesAt
    rwa [hpeq] at hpR
  let a : ℕ → ℂ := fun n => p n (fun _ => 1)
  have hp_apply : ∀ (n : ℕ) (z : ℂ), p n (fun _ => z) = a n * z ^ n := by
    intro n z
    have hfun : (fun _ : Fin n => z) = fun _ : Fin n => z • (1 : ℂ) := by ext; simp
    rw [hfun, (p n).map_smul_univ]
    simp [a, mul_comm]
  refine ⟨a, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    let R : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
    have hR_pos : (0 : ℝ≥0) < R := by change (0 : ℝ) < (‖z‖ + 1) / 2; linarith [norm_nonneg z]
    have hR_lt : (R : ℝ) < 1 := by change (‖z‖ + 1) / 2 < 1; linarith
    have hz_in : z ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      have : ENNReal.ofReal ‖z‖ < ENNReal.ofReal (R : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by change ‖z‖ < (‖z‖ + 1) / 2; linarith)
      simpa using this
    have hsum := (hp_all R hR_pos hR_lt).hasSum hz_in
    simpa [hp_apply] using hsum
  · intro r hr0 hr1
    let R : ℝ≥0 := ⟨(r + 1) / 2, by positivity⟩
    have hR_pos : (0 : ℝ≥0) < R := by change (0 : ℝ) < (r + 1) / 2; linarith
    have hR_lt : (R : ℝ) < 1 := by change (r + 1) / 2 < 1; linarith
    have hpR := hp_all R hR_pos hR_lt
    let rNN : ℝ≥0 := ⟨r, hr0⟩
    have hr_lt_R : (rNN : ℝ≥0∞) < p.radius := by
      have h1 : (rNN : ℝ≥0∞) < (R : ℝ≥0∞) := by
        exact_mod_cast (show (rNN : ℝ) < (R : ℝ) by change r < (r + 1) / 2; linarith)
      exact lt_of_lt_of_le h1 hpR.r_le
    have hsum := p.summable_norm_mul_pow hr_lt_R
    have hle : ∀ n : ℕ, ‖a n‖ * (rNN : ℝ) ^ n ≤ ‖p n‖ * (rNN : ℝ) ^ n := by
      intro n
      have h1 : ‖a n‖ ≤ ‖p n‖ := by
        have h0 := (p n).le_opNorm (fun _ : Fin n => (1 : ℂ))
        rw [Finset.prod_eq_one (fun _ _ => norm_one), mul_one] at h0
        exact h0
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n)
    exact Summable.of_nonneg_of_le (fun n => by positivity) hle hsum

private lemma qmp_polarCoord_symm :
    Measure.QuasiMeasurePreserving Complex.polarCoord.symm
      (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
  refine ⟨continuous_complex_polarCoord_symm.measurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  have h1 : ∫⁻ z in Metric.ball (0 : ℂ) 1, s.indicator (fun _ => (1 : ℝ≥0∞)) z = 0 := by
    rw [lintegral_indicator hs, setLIntegral_one, Measure.restrict_apply hs]
    rw [Measure.restrict_apply hs] at hs0
    exact hs0
  rw [lintegral_ball_polar] at h1
  have hae0 : ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π)),
      ENNReal.ofReal p.1 * s.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = 0 :=
    (lintegral_eq_zero_iff (by
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hs).comp continuous_complex_polarCoord_symm.measurable))).mp h1
  have hnull : (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π))
      (Complex.polarCoord.symm ⁻¹' s) = 0 := by
    have hae_not : ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π)),
        Complex.polarCoord.symm p ∉ s := by
      filter_upwards [hae0, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hmem
      intro hps
      rw [Set.indicator_of_mem hps, mul_one] at hp
      exact (ENNReal.ofReal_pos.mpr hmem.1.1).ne' hp
    rw [ae_iff] at hae_not
    simpa [Set.preimage] using hae_not
  rw [Measure.map_apply continuous_complex_polarCoord_symm.measurable hs]
  exact hnull

private lemma integral_disk_pow_mul_conj_holo {h : ℂ → ℂ} {a : ℕ → ℂ}
    (hh_int : IntegrableOn h (Metric.ball (0 : ℂ) 1) volume)
    (ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ => a n * z ^ n) (h z))
    (ha_norm : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖a n‖ * r ^ n))
    (m : ℕ) :
    ∫ z in Metric.ball (0 : ℂ) 1, z ^ m * starRingEnd ℂ (h z) =
      (π : ℂ) * starRingEnd ℂ (a m) / (m + 1 : ℂ) := by
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ => p.1 • ((Complex.polarCoord.symm p) ^ m *
        starRingEnd ℂ (h (Complex.polarCoord.symm p))))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π) volume := by
    have hmeas_ball : AEStronglyMeasurable (fun z : ℂ => z ^ m * starRingEnd ℂ (h z))
        (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      (continuous_pow m).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)
    have hint_ball : IntegrableOn (fun z : ℂ => z ^ m * starRingEnd ℂ (h z))
        (Metric.ball (0 : ℂ) 1) volume := by
      refine ⟨hmeas_ball, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hle : ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖z ^ m * starRingEnd ℂ (h z)‖ₑ ≤
          ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖h z‖ₑ := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_pow, RCLike.norm_conj]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
        nlinarith [norm_nonneg (h z)]
      exact lt_of_le_of_lt hle hh_int.2
    -- Transfer integrability to polar coordinates via lintegral_ball_polar
    have hmeas_p : AEStronglyMeasurable
        (fun p : ℝ × ℝ => p.1 • ((Complex.polarCoord.symm p) ^ m *
          starRingEnd ℂ (h (Complex.polarCoord.symm p))))
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π)) := by
      exact continuous_fst.aestronglyMeasurable.smul (hmeas_ball.comp_quasiMeasurePreserving qmp_polarCoord_symm)
    refine ⟨hmeas_p, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π,
        ‖p.1 • ((Complex.polarCoord.symm p) ^ m *
          starRingEnd ℂ (h (Complex.polarCoord.symm p)))‖ₑ =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖z ^ m * starRingEnd ℂ (h z)‖ₑ := by
      rw [lintegral_ball_polar]
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨r, θ⟩ hp => ?_
      rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1,
        ENNReal.ofReal_mul hp.1.1.le]
    rw [heq]
    exact hint_ball.2
  rw [integral_ball_polar, Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ θ in Set.Ioo (-π) π,
        r • ((Complex.polarCoord.symm (r, θ)) ^ m *
          starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ)))) =
        (2 * π : ℂ) * starRingEnd ℂ (a m) * (r : ℂ) ^ (2 * m + 1) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    let term : ℕ → ℝ → ℂ := fun n θ =>
      (r : ℂ) ^ (m + n + 1) * starRingEnd ℂ (a n) *
        Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hsum : ∀ θ : ℝ,
        HasSum (fun n : ℕ => term n θ)
          (r • ((Complex.polarCoord.symm (r, θ)) ^ m *
            starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))))) := by
      intro θ
      have hz_ball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr.1]
        exact hr.2
      have h1 := ((ha_sum _ hz_ball).map (starRingEnd ℂ) Complex.continuous_conj).mul_left
        ((r : ℂ) * (Complex.polarCoord.symm (r, θ)) ^ m)
      have htarget : (r : ℂ) * (Complex.polarCoord.symm (r, θ)) ^ m *
          starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))) =
          r • ((Complex.polarCoord.symm (r, θ)) ^ m *
            starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ)))) := by
        rw [Complex.real_smul]; ring
      rw [htarget] at h1
      refine h1.congr_fun fun n => ?_
      dsimp only [term, Function.comp_apply]
      rw [polarCoord_symm_eq_mul_exp]
      dsimp only
      rw [map_mul, map_pow, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      symm
      have hexp : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) =
          Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hrp : (r : ℂ) * (r : ℂ) ^ m * (r : ℂ) ^ n = (r : ℂ) ^ (m + n + 1) := by
        rw [pow_succ, pow_add]; ring
      calc (r : ℂ) * ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I))) *
            (starRingEnd ℂ (a n) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I))))
          = ((r : ℂ) * (r : ℂ) ^ m * (r : ℂ) ^ n) * starRingEnd ℂ (a n) *
              (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I))) := by ring
        _ = (r : ℂ) ^ (m + n + 1) * starRingEnd ℂ (a n) *
              Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [hrp, hexp]
    have hfun : (fun θ : ℝ =>
        r • ((Complex.polarCoord.symm (r, θ)) ^ m *
          starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))))) =
        fun θ : ℝ => ∑' n : ℕ, term n θ := by
      ext θ; exact (hsum θ).tsum_eq.symm
    rw [hfun]
    have hint_t : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (Set.Ioo (-π) π)) := by
      intro n
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
    rw [integral_tsum hint_t (by
      have hterm_n : ∀ n : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ =
          ENNReal.ofReal ((2 * π * r ^ (m + 1)) * (‖a n‖ * r ^ n)) := by
        intro n
        have hc : ∀ θ : ℝ, ‖term n θ‖ₑ = ENNReal.ofReal (r ^ (m + 1) * (‖a n‖ * r ^ n)) := by
          intro θ
          rw [← ofReal_norm]
          dsimp only [term]
          have hexp1 : ‖Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have harg : ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
                ((((m : ℤ) - (n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp1, mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr.1, RCLike.norm_conj]
          congr 1; rw [pow_add, pow_succ, pow_succ]; ring
        simp_rw [hc]
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hterm_n]
      have hsr := (ha_norm r hr.1.le hr.2).mul_left (2 * π * r ^ (m + 1))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsr]
      exact ENNReal.ofReal_ne_top)]
    have heval : ∀ n : ℕ, ∫ θ in Set.Ioo (-π) π, term n θ =
        if n = m then (2 * π : ℂ) * starRingEnd ℂ (a m) * (r : ℂ) ^ (2 * m + 1) else 0 := by
      intro n
      dsimp only [term]
      rw [integral_const_mul, integral_exp_mul_I_Ioo]
      split_ifs with h1 h2 h2
      · subst h2; rw [two_mul]; ring
      · exact absurd (Int.ofNat.inj (sub_eq_zero.mp h1)).symm h2
      · subst h2; simp at h1
      · simp
    simp_rw [heval]
    rw [tsum_ite_eq]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hfun : (fun r : ℝ => (2 * π : ℂ) * starRingEnd ℂ (a m) * (r : ℂ) ^ (2 * m + 1)) =
      fun r : ℝ => ((2 * π : ℂ) * starRingEnd ℂ (a m)) * ((r ^ (2 * m + 1) : ℝ) : ℂ) := by
    ext r; push_cast; rfl
  rw [hfun, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
  have hint_pow : ∫ r in (0 : ℝ)..1, r ^ (2 * m + 1) = (1 : ℝ) / (2 * (m : ℝ) + 2) := by
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (2 * m + 1 + 1) / (2 * m + 1 + 1 : ℝ))
          (r ^ (2 * m + 1)) r := by
      intro r _
      have h1 := (hasDerivAt_pow (2 * m + 1 + 1) r).div_const (2 * m + 1 + 1 : ℝ)
      have hne : (2 * m + 1 + 1 : ℝ) ≠ 0 := by positivity
      simpa [Nat.cast_add, mul_div_cancel_left₀ _ hne] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow _).intervalIntegrable 0 1)]
    have h0 : (0 : ℝ) ^ (2 * m + 1 + 1) = 0 := zero_pow (by omega)
    rw [one_pow, h0, zero_div, sub_zero]
    congr 1; ring
  rw [hint_pow]
  push_cast
  have hden1 : (2 * (m : ℂ) + 2) ≠ 0 := by
    have : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    exact_mod_cast this.ne'
  have hden2 : ((m : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  field_simp [hden1, hden2]

private lemma integral_polar_inner_lt {h : ℂ → ℂ} {a : ℕ → ℂ} {ζ : ℂ}
    (hζ_norm : ‖ζ‖ < 1)
    (ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ => a n * z ^ n) (h z))
    (ha_norm : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖a n‖ * r ^ n))
    {r : ℝ} (hr0 : 0 < r) (hrζ : r < ‖ζ‖) :
    ∫ θ in Set.Ioo (-π) π,
      r • (starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))) /
        (ζ - Complex.polarCoord.symm (r, θ))) =
      ∑' n : ℕ, (2 * π : ℂ) * starRingEnd ℂ (a n) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1)) := by
  have hr1 : r < 1 := lt_trans hrζ hζ_norm
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hrζ; linarith
  let term : ℕ → ℝ → ℂ := fun n θ =>
    starRingEnd ℂ (a n) *
      (r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
        (ζ - Complex.polarCoord.symm (r, θ))))
  have hcongr : ∀ θ : ℝ,
      r • (starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))) /
        (ζ - Complex.polarCoord.symm (r, θ))) = ∑' n : ℕ, term n θ := by
    intro θ
    have hz_ball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]
      exact hr1
    have h1 := (((ha_sum _ hz_ball).map (starRingEnd ℂ) Complex.continuous_conj).mul_right
      (ζ - Complex.polarCoord.symm (r, θ))⁻¹).mul_left (r : ℂ)
    symm
    refine (h1.congr_fun fun n => ?_).tsum_eq.trans ?_
    · dsimp only [term, Function.comp_apply]
      rw [Complex.real_smul, map_mul, map_pow, div_eq_mul_inv]; ring
    · rw [Complex.real_smul, div_eq_mul_inv]
  simp_rw [hcongr]
  have hm_t : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (Set.Ioo (-π) π)) := by
    intro n
    have hfun : term n = fun θ =>
        (starRingEnd ℂ (a n) * (r : ℂ)) *
          ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n *
            (ζ - Complex.polarCoord.symm (r, θ))⁻¹) := by
      ext θ; dsimp only [term]; rw [Complex.real_smul, div_eq_mul_inv]; ring
    rw [hfun]
    have hpc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (r, θ)) :=
      continuous_complex_polarCoord_symm.comp (continuous_const.prodMk continuous_id)
    exact continuous_const.aestronglyMeasurable.mul
      (((Complex.continuous_conj.comp hpc).pow n).aestronglyMeasurable.mul
        ((continuous_const.sub hpc).measurable.inv.aestronglyMeasurable))
  have htsum_ne : ∑' n : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ ≤
        ENNReal.ofReal ((2 * π * r / (‖ζ‖ - r)) * (‖a n‖ * r ^ n)) := by
      intro n
      have hc : ∀ θ : ℝ, ‖term n θ‖ₑ ≤
          ENNReal.ofReal ((r / (‖ζ‖ - r)) * (‖a n‖ * r ^ n)) := by
        intro θ
        rw [← ofReal_norm]
        dsimp only [term]
        rw [norm_mul, RCLike.norm_conj, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
          norm_div, norm_pow, RCLike.norm_conj, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hden : ‖ζ‖ - r ≤ ‖ζ - Complex.polarCoord.symm (r, θ)‖ := by
          have htri := norm_sub_norm_le ζ (Complex.polarCoord.symm (r, θ))
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr0] at htri
          linarith
        have hinv : ‖ζ - Complex.polarCoord.symm (r, θ)‖⁻¹ ≤ (‖ζ‖ - r)⁻¹ :=
          inv_anti₀ (sub_pos.mpr hrζ) hden
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hnonneg : 0 ≤ ‖a n‖ * r * r ^ n := by positivity
        calc ‖a n‖ * (r * (r ^ n * ‖ζ - Complex.polarCoord.symm (r, θ)‖⁻¹))
            = (‖a n‖ * r * r ^ n) * ‖ζ - Complex.polarCoord.symm (r, θ)‖⁻¹ := by ring
          _ ≤ (‖a n‖ * r * r ^ n) * (‖ζ‖ - r)⁻¹ := mul_le_mul_of_nonneg_left hinv hnonneg
          _ = r * (‖ζ‖ - r)⁻¹ * (‖a n‖ * r ^ n) := by ring
      calc ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ
          ≤ ∫⁻ _θ in Set.Ioo (-π) π,
              ENNReal.ofReal ((r / (‖ζ‖ - r)) * (‖a n‖ * r ^ n)) :=
            setLIntegral_mono' measurableSet_Ioo fun θ _ => hc θ
        _ = ENNReal.ofReal ((r / (‖ζ‖ - r)) * (‖a n‖ * r ^ n)) *
              volume (Set.Ioo (-π) π) := setLIntegral_const _ _
        _ = ENNReal.ofReal ((2 * π * r / (‖ζ‖ - r)) * (‖a n‖ * r ^ n)) := by
            rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    have hsr := (ha_norm r hr0.le hr1).mul_left (2 * π * r / (‖ζ‖ - r))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsr]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hm_t htsum_ne]
  congr 1
  ext n
  dsimp only [term]
  rw [integral_const_mul]
  have hinner_n : ∫ θ in Set.Ioo (-π) π,
      r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
        (ζ - Complex.polarCoord.symm (r, θ))) =
      (2 * π : ℂ) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1)) := by
    let t' : ℕ → ℝ → ℂ := fun k θ =>
      ((r : ℂ) ^ (n + k + 1) / ζ ^ (k + 1)) *
        Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hsum' : ∀ θ : ℝ,
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ))) = ∑' k : ℕ, t' k θ := by
      intro θ
      have hw := polarCoord_symm_eq_mul_exp (r, θ)
      dsimp only at hw
      have hratio : ‖Complex.polarCoord.symm (r, θ) / ζ‖ < 1 := by
        rw [norm_div, Complex.norm_polarCoord_symm, abs_of_pos hr0,
          div_lt_one (norm_pos_iff.mpr hζ0)]
        exact hrζ
      have hmul := (hasSum_geometric_of_norm_lt_one hratio).mul_left
        ((r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n / ζ)
      have htarget : (r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n / ζ *
          (1 - Complex.polarCoord.symm (r, θ) / ζ)⁻¹ =
          r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            (ζ - Complex.polarCoord.symm (r, θ))) := by
        rw [Complex.real_smul]
        have h1 : 1 - Complex.polarCoord.symm (r, θ) / ζ =
            (ζ - Complex.polarCoord.symm (r, θ)) / ζ := by field_simp [hζ0]
        rw [h1]; field_simp [hζ0]
      rw [htarget] at hmul
      symm
      refine (hmul.congr_fun fun k => ?_).tsum_eq
      dsimp only [t']
      rw [hw, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_pow, div_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_eq : Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) *
          Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hpow_r : (r : ℂ) * (r : ℂ) ^ n * (r : ℂ) ^ k = (r : ℂ) ^ (n + k + 1) := by
        rw [pow_succ, pow_add]; ring
      have hpow_ζ : ζ * ζ ^ k = ζ ^ (k + 1) := by rw [pow_succ]; ring
      symm
      calc (r : ℂ) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I))) / ζ *
            ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) / ζ ^ k)
          = ((r : ℂ) * (r : ℂ) ^ n * (r : ℂ) ^ k) / (ζ * ζ ^ k) *
              (Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) *
                Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = (r : ℂ) ^ (n + k + 1) / ζ ^ (k + 1) *
              Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [hpow_r, hpow_ζ, hexp_eq]
    simp_rw [hsum']
    have hm_t' : ∀ k : ℕ, AEStronglyMeasurable (t' k) (volume.restrict (Set.Ioo (-π) π)) :=
      fun k => (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const))).aestronglyMeasurable
    have htsum_ne' : ∑' k : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖t' k θ‖ₑ ≠ ⊤ := by
      have htn : ∀ k : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖t' k θ‖ₑ =
          ENNReal.ofReal ((2 * π) * (r ^ (n + 1) / ‖ζ‖) * (r / ‖ζ‖) ^ k) := by
        intro k
        have hc : ∀ θ : ℝ, ‖t' k θ‖ₑ =
            ENNReal.ofReal ((r ^ (n + 1) / ‖ζ‖) * (r / ‖ζ‖) ^ k) := by
          intro θ
          rw [← ofReal_norm]; dsimp only [t']
          have hexp1 : ‖Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have harg : ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
                ((((k : ℤ) - (n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp1, mul_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0, div_pow]
          congr 1; rw [pow_add, pow_succ, pow_succ]; ring
        simp_rw [hc]
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [htn]
      have hgr : Summable (fun k : ℕ => (2 * π) * (r ^ (n + 1) / ‖ζ‖) * (r / ‖ζ‖) ^ k) :=
        (summable_geometric_of_lt_one (by positivity)
          ((div_lt_one (norm_pos_iff.mpr hζ0)).mpr hrζ)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgr]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum hm_t' htsum_ne']
    have hev : ∀ k : ℕ, ∫ θ in Set.Ioo (-π) π, t' k θ =
        if k = n then (2 * π : ℂ) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1)) else 0 := by
      intro k
      dsimp only [t']
      rw [integral_const_mul, integral_exp_mul_I_Ioo]
      split_ifs with h1 h2 h2
      · subst h2; rw [two_mul]; ring
      · exact absurd (Int.ofNat.inj (sub_eq_zero.mp h1)) h2
      · subst h2; simp at h1
      · simp
    simp_rw [hev]
    rw [tsum_ite_eq]
  rw [hinner_n]
  ring

private lemma integral_polar_inner_gt {h : ℂ → ℂ} {a : ℕ → ℂ} {ζ : ℂ}
    (ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ => a n * z ^ n) (h z))
    (ha_norm : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖a n‖ * r ^ n))
    {r : ℝ} (hrζ : ‖ζ‖ < r) (hr1 : r < 1) :
    ∫ θ in Set.Ioo (-π) π,
      r • (starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))) /
        (ζ - Complex.polarCoord.symm (r, θ))) = 0 := by
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg ζ) hrζ
  let term : ℕ → ℝ → ℂ := fun n θ =>
    starRingEnd ℂ (a n) *
      (r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
        (ζ - Complex.polarCoord.symm (r, θ))))
  have hcongr : ∀ θ : ℝ,
      r • (starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))) /
        (ζ - Complex.polarCoord.symm (r, θ))) = ∑' n : ℕ, term n θ := by
    intro θ
    have hz_ball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]
      exact hr1
    have h1 := (((ha_sum _ hz_ball).map (starRingEnd ℂ) Complex.continuous_conj).mul_right
      (ζ - Complex.polarCoord.symm (r, θ))⁻¹).mul_left (r : ℂ)
    symm
    refine (h1.congr_fun fun n => ?_).tsum_eq.trans ?_
    · dsimp only [term, Function.comp_apply]
      rw [Complex.real_smul, map_mul, map_pow, div_eq_mul_inv]; ring
    · rw [Complex.real_smul, div_eq_mul_inv]
  simp_rw [hcongr]
  have hm_t : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (Set.Ioo (-π) π)) := by
    intro n
    have hfun : term n = fun θ =>
        (starRingEnd ℂ (a n) * (r : ℂ)) *
          ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n *
            (ζ - Complex.polarCoord.symm (r, θ))⁻¹) := by
      ext θ; dsimp only [term]; rw [Complex.real_smul, div_eq_mul_inv]; ring
    rw [hfun]
    have hpc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (r, θ)) :=
      continuous_complex_polarCoord_symm.comp (continuous_const.prodMk continuous_id)
    exact continuous_const.aestronglyMeasurable.mul
      (((Complex.continuous_conj.comp hpc).pow n).aestronglyMeasurable.mul
        ((continuous_const.sub hpc).measurable.inv.aestronglyMeasurable))
  have htsum_ne : ∑' n : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ ≤
        ENNReal.ofReal ((2 * π * r / (r - ‖ζ‖)) * (‖a n‖ * r ^ n)) := by
      intro n
      have hc : ∀ θ : ℝ, ‖term n θ‖ₑ ≤
          ENNReal.ofReal ((r / (r - ‖ζ‖)) * (‖a n‖ * r ^ n)) := by
        intro θ
        rw [← ofReal_norm]
        dsimp only [term]
        rw [norm_mul, RCLike.norm_conj, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
          norm_div, norm_pow, RCLike.norm_conj, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hden : r - ‖ζ‖ ≤ ‖ζ - Complex.polarCoord.symm (r, θ)‖ := by
          have htri := norm_sub_norm_le (Complex.polarCoord.symm (r, θ)) ζ
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr0, norm_sub_rev] at htri
          linarith
        have hinv : ‖ζ - Complex.polarCoord.symm (r, θ)‖⁻¹ ≤ (r - ‖ζ‖)⁻¹ :=
          inv_anti₀ (sub_pos.mpr hrζ) hden
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hnonneg : 0 ≤ ‖a n‖ * r * r ^ n := by positivity
        calc ‖a n‖ * (r * (r ^ n * ‖ζ - Complex.polarCoord.symm (r, θ)‖⁻¹))
            = (‖a n‖ * r * r ^ n) * ‖ζ - Complex.polarCoord.symm (r, θ)‖⁻¹ := by ring
          _ ≤ (‖a n‖ * r * r ^ n) * (r - ‖ζ‖)⁻¹ := mul_le_mul_of_nonneg_left hinv hnonneg
          _ = r * (r - ‖ζ‖)⁻¹ * (‖a n‖ * r ^ n) := by ring
      calc ∫⁻ θ in Set.Ioo (-π) π, ‖term n θ‖ₑ
          ≤ ∫⁻ _θ in Set.Ioo (-π) π,
              ENNReal.ofReal ((r / (r - ‖ζ‖)) * (‖a n‖ * r ^ n)) :=
            setLIntegral_mono' measurableSet_Ioo fun θ _ => hc θ
        _ = ENNReal.ofReal ((r / (r - ‖ζ‖)) * (‖a n‖ * r ^ n)) *
              volume (Set.Ioo (-π) π) := setLIntegral_const _ _
        _ = ENNReal.ofReal ((2 * π * r / (r - ‖ζ‖)) * (‖a n‖ * r ^ n)) := by
            rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    have hsr := (ha_norm r hr0.le hr1).mul_left (2 * π * r / (r - ‖ζ‖))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsr]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hm_t htsum_ne]
  have hzero_n : ∀ n : ℕ, ∫ θ in Set.Ioo (-π) π, term n θ = 0 := by
    intro n
    dsimp only [term]
    rw [integral_const_mul]
    have hinner_n : ∫ θ in Set.Ioo (-π) π,
        r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
          (ζ - Complex.polarCoord.symm (r, θ))) = 0 := by
      let t' : ℕ → ℝ → ℂ := fun k θ =>
        -(((r : ℂ) ^ n * ζ ^ k) / (r : ℂ) ^ k) *
          Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
      have hsum' : ∀ θ : ℝ,
          r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            (ζ - Complex.polarCoord.symm (r, θ))) = ∑' k : ℕ, t' k θ := by
        intro θ
        have hw := polarCoord_symm_eq_mul_exp (r, θ)
        dsimp only at hw
        have hw0 : Complex.polarCoord.symm (r, θ) ≠ 0 := by
          rw [hw]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
        have hratio : ‖ζ / Complex.polarCoord.symm (r, θ)‖ < 1 := by
          rw [norm_div, Complex.norm_polarCoord_symm, abs_of_pos hr0, div_lt_one hr0]
          exact hrζ
        have hmul := (hasSum_geometric_of_norm_lt_one hratio).mul_left
          (-((r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            Complex.polarCoord.symm (r, θ)))
        have htarget : -((r : ℂ) * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
            Complex.polarCoord.symm (r, θ)) * (1 - ζ / Complex.polarCoord.symm (r, θ))⁻¹ =
            r • ((starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ n /
              (ζ - Complex.polarCoord.symm (r, θ))) := by
          rw [Complex.real_smul]
          have h1 : 1 - ζ / Complex.polarCoord.symm (r, θ) =
              (Complex.polarCoord.symm (r, θ) - ζ) / Complex.polarCoord.symm (r, θ) := by
            field_simp [hw0]
          rw [h1, show ζ - Complex.polarCoord.symm (r, θ) =
            -(Complex.polarCoord.symm (r, θ) - ζ) by ring]
          field_simp [hw0]
        rw [htarget] at hmul
        symm
        refine (hmul.congr_fun fun k => ?_).tsum_eq
        dsimp only [t']
        rw [hw, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_pow, div_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp_eq : Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) /
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) =
            Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        symm
        calc -((r : ℂ) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I))) /
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              (ζ ^ k / ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))))
            = -(((r : ℂ) ^ n * ζ ^ k) / (r : ℂ) ^ k) *
                (Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) /
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)))) := by
              field_simp [hrC, Complex.exp_ne_zero]
          _ = -(((r : ℂ) ^ n * ζ ^ k) / (r : ℂ) ^ k) *
                Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
              rw [hexp_eq]
      simp_rw [hsum']
      have hm_t' : ∀ k : ℕ, AEStronglyMeasurable (t' k) (volume.restrict (Set.Ioo (-π) π)) :=
        fun k => (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const))).aestronglyMeasurable
      have htsum_ne' : ∑' k : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖t' k θ‖ₑ ≠ ⊤ := by
        have htn : ∀ k : ℕ, ∫⁻ θ in Set.Ioo (-π) π, ‖t' k θ‖ₑ =
            ENNReal.ofReal ((2 * π) * r ^ n * (‖ζ‖ / r) ^ k) := by
          intro k
          have hc : ∀ θ : ℝ, ‖t' k θ‖ₑ = ENNReal.ofReal (r ^ n * (‖ζ‖ / r) ^ k) := by
            intro θ
            rw [← ofReal_norm]; dsimp only [t']
            have hexp1 : ‖Complex.exp (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
              have harg : (((-(n + k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
                  ((((-(n + k + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hexp1, mul_one, norm_neg, norm_div, norm_mul, norm_pow, norm_pow,
              norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_pow]
            congr 1; ring
          simp_rw [hc]
          rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [htn]
        have hgr : Summable (fun k : ℕ => (2 * π) * r ^ n * (‖ζ‖ / r) ^ k) :=
          (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hrζ)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgr]
        exact ENNReal.ofReal_ne_top
      rw [integral_tsum hm_t' htsum_ne']
      have hev : ∀ k : ℕ, ∫ θ in Set.Ioo (-π) π, t' k θ = 0 := by
        intro k; dsimp only [t']
        rw [integral_const_mul, integral_exp_mul_I_Ioo]
        have hne : -(n + k + 1 : ℤ) ≠ 0 := by omega
        rw [if_neg hne, mul_zero]
      simp_rw [hev, tsum_zero]
    rw [hinner_n, mul_zero]
  simp_rw [hzero_n, tsum_zero]

private lemma integral_disk_kernel_mul_conj_holo_eq_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hh_int : IntegrableOn h (Metric.ball (0 : ℂ) 1) volume)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ∫ z in Metric.ball (0 : ℂ) 1,
      ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
        starRingEnd ℂ (h z) = 0 := by
  have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
  obtain ⟨a, ha_sum, ha_norm⟩ := holo_power_series_on_disk hh
  -- Integrability of both pieces
  have hint1 : IntegrableOn (fun z : ℂ => starRingEnd ℂ (h z) / (ζ - z))
      (Metric.ball (0 : ℂ) 1) volume := by
    -- Split into |z - ζ| < δ (where h is bounded) and |z - ζ| ≥ δ (where 1/|ζ - z| ≤ 1/δ)
    let δ : ℝ := (1 - ‖ζ‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hsub_cl : Metric.closedBall ζ δ ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have : ‖z‖ ≤ ‖ζ‖ + ‖z - ζ‖ := norm_le_insert' z ζ
      dsimp only [δ] at hz
      linarith
    obtain ⟨Mh, hMh⟩ := (isCompact_closedBall ζ δ).exists_bound_of_continuousOn
      (hh.continuousOn.mono hsub_cl)
    have hMh0 : 0 ≤ max Mh 0 := le_max_right _ _
    have hmeas : AEStronglyMeasurable (fun z : ℂ => starRingEnd ℂ (h z) / (ζ - z))
        (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      have hfun : (fun z : ℂ => starRingEnd ℂ (h z) / (ζ - z)) =
          fun z => starRingEnd ℂ (h z) * (ζ - z)⁻¹ := by ext z; rw [div_eq_mul_inv]
      rw [hfun]
      exact (Complex.continuous_conj.comp_aestronglyMeasurable hh_int.aestronglyMeasurable).mul
        (continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖starRingEnd ℂ (h z) / (ζ - z)‖ₑ ≤
          ENNReal.ofReal (max Mh 0) * ENNReal.ofReal ‖z - ζ‖⁻¹ +
            ENNReal.ofReal δ⁻¹ * ‖h z‖ₑ := by
      intro z _
      rw [← ofReal_norm, ← ofReal_norm, norm_div, RCLike.norm_conj, norm_sub_rev, div_eq_mul_inv]
      by_cases hz_cl : z ∈ Metric.closedBall ζ δ
      · refine le_trans ?_ le_self_add
        rw [← ENNReal.ofReal_mul hMh0]
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_right ((hMh z hz_cl).trans (le_max_left _ _))
          (inv_nonneg.mpr (norm_nonneg _))
      · refine le_trans ?_ le_add_self
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz_cl
        have hinv : ‖z - ζ‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hz_cl.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖starRingEnd ℂ (h z) / (ζ - z)‖ₑ
        ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1,
            (ENNReal.ofReal (max Mh 0) * ENNReal.ofReal ‖z - ζ‖⁻¹ +
              ENNReal.ofReal δ⁻¹ * ‖h z‖ₑ) := setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal (max Mh 0) *
            (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖z - ζ‖⁻¹) +
          ENNReal.ofReal δ⁻¹ * (∫⁻ z in Metric.ball (0 : ℂ) 1, ‖h z‖ₑ) := by
          have hm_inv : Measurable (fun z : ℂ => ENNReal.ofReal ‖z - ζ‖⁻¹) :=
            ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.inv)
          have hm_left : Measurable (fun z : ℂ => ENNReal.ofReal (max Mh 0) * ENNReal.ofReal ‖z - ζ‖⁻¹) :=
            measurable_const.mul hm_inv
          rw [lintegral_add_left hm_left,
            lintegral_const_mul _ hm_inv,
            lintegral_const_mul'' _ hh_int.aestronglyMeasurable.enorm]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
          · exact lt_of_le_of_lt (mul_le_mul' le_rfl (lintegral_inv_sub_ball_le hζ))
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_int.2
  have hint2 : IntegrableOn
      (fun z : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * starRingEnd ℂ (h z))
      (Metric.ball (0 : ℂ) 1) volume := by
    have hmeas : AEStronglyMeasurable
        (fun z : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * starRingEnd ℂ (h z))
        (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      have hfun : (fun z : ℂ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) *
          starRingEnd ℂ (h z)) =
          fun z => (starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹) * starRingEnd ℂ (h z) := by
        ext z; rw [div_eq_mul_inv]
      rw [hfun]
      exact (measurable_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id)).measurable.inv).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ z in Metric.ball (0 : ℂ) 1,
          ‖(starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * starRingEnd ℂ (h z)‖ₑ
        ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal (1 - ‖ζ‖)⁻¹ * ‖h z‖ₑ := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          rw [Metric.mem_ball, dist_zero_right] at hz
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hζ_norm).le),
            norm_mul, norm_div, RCLike.norm_conj, RCLike.norm_conj, div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal ?_
          have hden : 1 - ‖ζ‖ ≤ ‖1 - starRingEnd ℂ ζ * z‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ζ * z)
            rw [norm_one, norm_mul, RCLike.norm_conj] at htri
            nlinarith [norm_nonneg ζ, norm_nonneg z]
          have h1 : ‖ζ‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹ ≤ 1 * (1 - ‖ζ‖)⁻¹ :=
            mul_le_mul hζ_norm.le (inv_anti₀ (sub_pos.mpr hζ_norm) hden)
              (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
          rw [one_mul] at h1
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ENNReal.ofReal (1 - ‖ζ‖)⁻¹ * ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖h z‖ₑ :=
          lintegral_const_mul'' _ hh_int.aestronglyMeasurable.enorm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_int.2
  -- Rewrite LHS as difference of two integrals
  have hsplit : ∫ z in Metric.ball (0 : ℂ) 1,
      ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
        starRingEnd ℂ (h z) =
      (∫ z in Metric.ball (0 : ℂ) 1, starRingEnd ℂ (h z) / (ζ - z)) -
        ∫ z in Metric.ball (0 : ℂ) 1,
          (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * starRingEnd ℂ (h z) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_ae measurableSet_ball ?_
    have hne : ∀ᵐ z ∂volume, z ≠ ζ := by rw [ae_iff]; simp
    filter_upwards [hne] with z hzζ hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : 1 - starRingEnd ℂ ζ * z ≠ 0 := by
      intro h0
      have hnorm : ‖starRingEnd ℂ ζ * z‖ = 1 := by
        rw [show starRingEnd ℂ ζ * z = 1 from (sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, RCLike.norm_conj] at hnorm
      nlinarith [norm_nonneg ζ, norm_nonneg z]
    have h2 : ζ - z ≠ 0 := sub_ne_zero.mpr hzζ.symm
    have hnorm_sq : ((‖ζ‖ : ℝ) ^ 2 : ℂ) = ζ * starRingEnd ℂ ζ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hnorm_sq]
    field_simp [h1, h2]
    ring
  rw [hsplit, sub_eq_zero]
  -- Evaluate the second integral: π * ∑' n, ā_n * ζ̄^(n+1) / (n+1)
  have hI2 : ∫ z in Metric.ball (0 : ℂ) 1,
      (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * starRingEnd ℂ (h z) =
      ∑' n : ℕ, (π : ℂ) * starRingEnd ℂ (a n) * (starRingEnd ℂ ζ) ^ (n + 1) / (n + 1 : ℂ) := by
    let term : ℕ → ℂ → ℂ := fun n z =>
      (starRingEnd ℂ ζ) ^ (n + 1) * (z ^ n * starRingEnd ℂ (h z))
    have hcongr : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * starRingEnd ℂ (h z) =
          ∑' n : ℕ, term n z := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hζz : ‖starRingEnd ℂ ζ * z‖ < 1 := by
        rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg ζ, norm_nonneg z]
      have hgeom := (hasSum_geometric_of_norm_lt_one hζz).mul_left (starRingEnd ℂ ζ)
      have hmul := hgeom.mul_right (starRingEnd ℂ (h z))
      rw [← div_eq_mul_inv] at hmul
      symm
      refine (hmul.congr_fun fun n => ?_).tsum_eq
      dsimp only [term]
      rw [mul_pow, pow_succ]; ring
    rw [setIntegral_congr_fun measurableSet_ball hcongr]
    have hm_t : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      intro n
      exact continuous_const.aestronglyMeasurable.mul ((continuous_pow n).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hh_int.aestronglyMeasurable))
    have htsum_ne : ∑' n : ℕ, ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖term n z‖ₑ ≠ ⊤ := by
      have hle : ∀ n : ℕ, ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖term n z‖ₑ ≤
          ENNReal.ofReal (‖ζ‖ ^ (n + 1)) * ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖h z‖ₑ := by
        intro n
        calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖term n z‖ₑ
            ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖ζ‖ ^ (n + 1)) * ‖h z‖ₑ := by
              refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
              rw [Metric.mem_ball, dist_zero_right] at hz
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
              dsimp only [term]
              rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, RCLike.norm_conj]
              refine ENNReal.ofReal_le_ofReal ?_
              have hz1 : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
              have h1 : ‖z‖ ^ n * ‖h z‖ ≤ 1 * ‖h z‖ :=
                mul_le_mul_of_nonneg_right hz1 (norm_nonneg _)
              rw [one_mul] at h1
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ENNReal.ofReal (‖ζ‖ ^ (n + 1)) * ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖h z‖ₑ :=
              lintegral_const_mul'' _ hh_int.aestronglyMeasurable.enorm
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [ENNReal.tsum_mul_right]
      have hgeom : Summable (fun n : ℕ => ‖ζ‖ ^ (n + 1)) :=
        (summable_geometric_of_lt_one (norm_nonneg ζ) hζ_norm).comp_injective Nat.succ_injective
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh_int.2.ne
    rw [integral_tsum hm_t htsum_ne]
    congr 1
    ext n
    dsimp only [term]
    rw [integral_const_mul, integral_disk_pow_mul_conj_holo hh_int ha_sum ha_norm n]
    ring
  -- Evaluate the first integral via polar coordinates and show it equals the same series
  have hI1 : ∫ z in Metric.ball (0 : ℂ) 1, starRingEnd ℂ (h z) / (ζ - z) =
      ∑' n : ℕ, (π : ℂ) * starRingEnd ℂ (a n) * (starRingEnd ℂ ζ) ^ (n + 1) / (n + 1 : ℂ) := by
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ => p.1 • (starRingEnd ℂ (h (Complex.polarCoord.symm p)) /
          (ζ - Complex.polarCoord.symm p)))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π) volume := by
      refine ⟨continuous_fst.aestronglyMeasurable.smul
        (hint1.aestronglyMeasurable.comp_quasiMeasurePreserving qmp_polarCoord_symm), ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have heq : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π,
          ‖p.1 • (starRingEnd ℂ (h (Complex.polarCoord.symm p)) /
            (ζ - Complex.polarCoord.symm p))‖ₑ =
          ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖starRingEnd ℂ (h z) / (ζ - z)‖ₑ := by
        rw [lintegral_ball_polar]
        refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨r, θ⟩ hp => ?_
        rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1,
          ENNReal.ofReal_mul hp.1.1.le]
      rw [heq]
      exact hint1.2
    rw [integral_ball_polar, Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
    have hinner_lt := fun (r : ℝ) hr0 hrζ => integral_polar_inner_lt (r := r) hζ_norm ha_sum ha_norm hr0 hrζ
    have hinner_gt := fun (r : ℝ) hrζ hr1 => integral_polar_inner_gt (ζ := ζ) (r := r) ha_sum ha_norm hrζ hr1
    -- Integrate over r ∈ (0, 1)
    have hae : ∀ᵐ r ∂volume, r ∈ Set.Ioo (0 : ℝ) 1 →
        (∫ θ in Set.Ioo (-π) π,
          r • (starRingEnd ℂ (h (Complex.polarCoord.symm (r, θ))) /
            (ζ - Complex.polarCoord.symm (r, θ)))) =
        (Set.Ioo (0 : ℝ) ‖ζ‖).indicator
          (fun r => ∑' n : ℕ, (2 * π : ℂ) * starRingEnd ℂ (a n) *
            ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1))) r := by
      have hne : ∀ᵐ r ∂volume, r ≠ ‖ζ‖ := by rw [ae_iff]; simp
      filter_upwards [hne] with r hneq hr
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) ‖ζ‖ from ⟨hr.1, hlt⟩)]
        exact hinner_lt r hr.1 hlt
      · rw [Set.indicator_of_notMem (fun h0 => not_lt_of_gt hgt h0.2)]
        exact hinner_gt r hgt hr.2
    rw [setIntegral_congr_ae measurableSet_Ioo hae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hζ_norm.le)]
    by_cases hζ0 : ζ = 0
    · subst hζ0
      simp
    · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      let g : ℕ → ℝ → ℂ := fun n r =>
        (2 * π : ℂ) * starRingEnd ℂ (a n) * ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1))
      have hm_g : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioo (0 : ℝ) ‖ζ‖)) := by
        intro n
        exact (continuous_const.mul
          (((Complex.continuous_ofReal.pow _).div_const _))).aestronglyMeasurable
      have htsum_ne : ∑' n : ℕ, ∫⁻ r in Set.Ioo (0 : ℝ) ‖ζ‖, ‖g n r‖ₑ ≠ ⊤ := by
        have hle : ∀ n : ℕ, ∫⁻ r in Set.Ioo (0 : ℝ) ‖ζ‖, ‖g n r‖ₑ ≤
            ENNReal.ofReal ((2 * π * ‖ζ‖) * (‖a n‖ * ‖ζ‖ ^ n)) := by
          intro n
          have hc : ∀ r ∈ Set.Ioo (0 : ℝ) ‖ζ‖, ‖g n r‖ₑ ≤
              ENNReal.ofReal ((2 * π) * (‖a n‖ * ‖ζ‖ ^ n)) := by
            intro r hr
            rw [← ofReal_norm]
            dsimp only [g]
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos, RCLike.norm_conj, norm_div, norm_pow,
              norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrp : r ^ (2 * n + 1) ≤ ‖ζ‖ ^ (2 * n + 1) :=
              pow_le_pow_left₀ hr.1.le hr.2.le _
            have hdiv : r ^ (2 * n + 1) / ‖ζ‖ ^ (n + 1) ≤ ‖ζ‖ ^ n := by
              rw [div_le_iff₀ (pow_pos hnorm_pos _)]
              calc r ^ (2 * n + 1) ≤ ‖ζ‖ ^ (2 * n + 1) := hrp
                _ = ‖ζ‖ ^ n * ‖ζ‖ ^ (n + 1) := by rw [← pow_add]; congr 1; ring
            have hnonneg : 0 ≤ 2 * π * ‖a n‖ := by positivity
            calc 2 * π * ‖a n‖ * (r ^ (2 * n + 1) / ‖ζ‖ ^ (n + 1))
                ≤ 2 * π * ‖a n‖ * ‖ζ‖ ^ n := mul_le_mul_of_nonneg_left hdiv hnonneg
              _ = 2 * π * (‖a n‖ * ‖ζ‖ ^ n) := by ring
          calc ∫⁻ r in Set.Ioo (0 : ℝ) ‖ζ‖, ‖g n r‖ₑ
              ≤ ∫⁻ _r in Set.Ioo (0 : ℝ) ‖ζ‖,
                  ENNReal.ofReal ((2 * π) * (‖a n‖ * ‖ζ‖ ^ n)) :=
                setLIntegral_mono' measurableSet_Ioo hc
            _ = ENNReal.ofReal ((2 * π) * (‖a n‖ * ‖ζ‖ ^ n)) * volume (Set.Ioo (0 : ℝ) ‖ζ‖) :=
                setLIntegral_const _ _
            _ = ENNReal.ofReal ((2 * π * ‖ζ‖) * (‖a n‖ * ‖ζ‖ ^ n)) := by
                rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
        have hsr := (ha_norm ‖ζ‖ (norm_nonneg ζ) hζ_norm).mul_left (2 * π * ‖ζ‖)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsr]
        exact ENNReal.ofReal_ne_top
      rw [integral_tsum hm_g htsum_ne]
      congr 1
      ext n
      dsimp only [g]
      have hfun : (fun r : ℝ => (2 * π : ℂ) * starRingEnd ℂ (a n) *
          ((r : ℂ) ^ (2 * n + 1) / ζ ^ (n + 1))) =
          fun r : ℝ => ((2 * π : ℂ) * starRingEnd ℂ (a n) / ζ ^ (n + 1)) *
            ((r ^ (2 * n + 1) : ℝ) : ℂ) := by
        ext r; push_cast; ring
      rw [hfun, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hnorm_pos.le, intervalIntegral.integral_ofReal]
      have hint_pow : ∫ r in (0 : ℝ)..‖ζ‖, r ^ (2 * n + 1) =
          (‖ζ‖ ^ (2 * n + 1 + 1) - (0 : ℝ) ^ (2 * n + 1 + 1)) / (2 * n + 1 + 1 : ℝ) := by
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) ‖ζ‖,
            HasDerivAt (fun t : ℝ => t ^ (2 * n + 1 + 1) / (2 * n + 1 + 1 : ℝ))
              (r ^ (2 * n + 1)) r := by
          intro r _
          have h1 := (hasDerivAt_pow (2 * n + 1 + 1) r).div_const (2 * n + 1 + 1 : ℝ)
          have hne : (2 * n + 1 + 1 : ℝ) ≠ 0 := by positivity
          simpa [Nat.cast_add, mul_div_cancel_left₀ _ hne] using h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_pow _).intervalIntegrable _ _), sub_div]
      rw [hint_pow]
      have hnorm_sq : ((‖ζ‖ : ℂ) ^ (2 * n + 2)) = ζ ^ (n + 1) * (starRingEnd ℂ ζ) ^ (n + 1) := by
        have h1 : (‖ζ‖ : ℂ) ^ 2 = ζ * starRingEnd ℂ ζ := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
        rw [h2, pow_mul, h1, mul_pow]
      have hzero : (0 : ℝ) ^ (2 * n + 1 + 1) = 0 := zero_pow (by omega)
      rw [hzero, sub_zero]
      push_cast
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, hnorm_sq]
      have hden1 : (2 * (n : ℂ) + 1 + 1) ≠ 0 := by
        have : (0 : ℝ) < 2 * (n : ℝ) + 1 + 1 := by positivity
        exact_mod_cast this.ne'
      have hden2 : ((n : ℂ) + 1) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      have hpow0 : ζ ^ (n + 1) ≠ 0 := pow_ne_zero _ hζ0
      field_simp [hpow0, hden1, hden2]
      ring
  rw [hI1, hI2]

private lemma canonicalSol_orthog_bergman {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hM : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hh_L2 : MemLp h 2 (volume.restrict (Metric.ball (0 : ℂ) 1))) :
    ∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h z) = 0 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hM 0 (Metric.mem_ball_self zero_lt_one))
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_ball_zero_one]
    exact ENNReal.ofReal_lt_top
  have hh_int : IntegrableOn h (Metric.ball (0 : ℂ) 1) volume :=
    hh_L2.integrable one_le_two
  unfold canonicalSol
  have hpull : (fun z : ℂ => (-(π : ℂ)⁻¹ *
      ∫ ζ in Metric.ball (0 : ℂ) 1,
        ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
      starRingEnd ℂ (h z)) =
      fun z : ℂ => -(π : ℂ)⁻¹ *
        ∫ ζ in Metric.ball (0 : ℂ) 1,
          (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
            starRingEnd ℂ (h z) := by
    ext z
    rw [mul_assoc, ← integral_mul_const]
  rw [hpull, integral_const_mul]
  suffices hzero : ∫ z in Metric.ball (0 : ℂ) 1,
      ∫ ζ in Metric.ball (0 : ℂ) 1,
        (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
          starRingEnd ℂ (h z) = 0 by
    rw [hzero, mul_zero]
  have hint_prod : Integrable
      (Function.uncurry fun z ζ : ℂ =>
        (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
          starRingEnd ℂ (h z))
      ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod (volume.restrict (Metric.ball (0 : ℂ) 1))) := by
    let μB := volume.restrict (Metric.ball (0 : ℂ) 1)
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun z ζ : ℂ =>
          (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
            starRingEnd ℂ (h z))
        (μB.prod μB) := by
      have hfun : (Function.uncurry fun z ζ : ℂ =>
          (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
            starRingEnd ℂ (h z)) =
          fun p : ℂ × ℂ =>
            ((1 - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) * u p.2 *
              ((1 - starRingEnd ℂ p.2 * p.1) * (p.2 - p.1))⁻¹) * starRingEnd ℂ (h p.1) := by
        ext ⟨z, ζ⟩; simp [Function.uncurry, div_eq_mul_inv]
      rw [hfun]
      have h1 : AEStronglyMeasurable (fun p : ℂ × ℂ => (1 - ((‖p.2‖ : ℝ) ^ 2 : ℂ))) (μB.prod μB) :=
        (continuous_const.sub
          ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).pow 2)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℂ × ℂ => u p.2) (μB.prod μB) := hu_meas.comp_snd
      have h3 : AEStronglyMeasurable
          (fun p : ℂ × ℂ => ((1 - starRingEnd ℂ p.2 * p.1) * (p.2 - p.1))⁻¹) (μB.prod μB) :=
        (((continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)).mul
          (continuous_snd.sub continuous_fst)).measurable.inv).aestronglyMeasurable
      have h4 : AEStronglyMeasurable (fun p : ℂ × ℂ => starRingEnd ℂ (h p.1)) (μB.prod μB) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hh_int.aestronglyMeasurable).comp_fst
      exact ((h1.mul h2).mul h3).mul h4
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, MeasureTheory.lintegral_prod _ hmeas.enorm]
    have hinner : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
          ‖(((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
            starRingEnd ℂ (h z)‖ₑ ≤
          ENNReal.ofReal (16 * π * M) * ‖h z‖ₑ := by
      intro z hz
      have hpt : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
          ‖(((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
            starRingEnd ℂ (h z)‖ₑ ≤
          (ENNReal.ofReal M * ‖h z‖ₑ) *
            (ENNReal.ofReal ‖ζ - z‖⁻¹ + ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹) := by
        have hne : ∀ᵐ ζ ∂volume, ζ ≠ z := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with ζ hζ hζz
        have hζ_norm : ‖ζ‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hζ
        have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
        have h1 : 1 - starRingEnd ℂ ζ * z ≠ 0 := by
          intro h0
          have hn : ‖starRingEnd ℂ ζ * z‖ = 1 := by
            rw [show starRingEnd ℂ ζ * z = 1 from (sub_eq_zero.mp h0).symm, norm_one]
          rw [norm_mul, RCLike.norm_conj] at hn
          nlinarith [norm_nonneg ζ, norm_nonneg z]
        have h2 : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
        have hnorm_sq : ((‖ζ‖ : ℝ) ^ 2 : ℂ) = ζ * starRingEnd ℂ ζ := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have halg : (1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z)) =
            (ζ - z)⁻¹ - starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹ := by
          rw [hnorm_sq]; field_simp [h1, h2]; ring
        have hrew : (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
            starRingEnd ℂ (h z) =
            ((ζ - z)⁻¹ - starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹) *
              (u ζ * starRingEnd ℂ (h z)) := by
          rw [← halg]; ring
        rw [hrew, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM0,
          ← ENNReal.ofReal_add (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have htri : ‖(ζ - z)⁻¹ - starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹‖ ≤
            ‖ζ - z‖⁻¹ + ‖1 - starRingEnd ℂ ζ * z‖⁻¹ := by
          calc ‖(ζ - z)⁻¹ - starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹‖
              ≤ ‖(ζ - z)⁻¹‖ + ‖starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹‖ := norm_sub_le _ _
            _ = ‖ζ - z‖⁻¹ + ‖ζ‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹ := by
                rw [norm_inv, norm_mul, RCLike.norm_conj, norm_inv]
            _ ≤ ‖ζ - z‖⁻¹ + 1 * ‖1 - starRingEnd ℂ ζ * z‖⁻¹ := by
                gcongr
            _ = ‖ζ - z‖⁻¹ + ‖1 - starRingEnd ℂ ζ * z‖⁻¹ := by rw [one_mul]
        have hprod : ‖u ζ‖ * ‖h z‖ ≤ M * ‖h z‖ :=
          mul_le_mul_of_nonneg_right (hM ζ hζ) (norm_nonneg _)
        calc ‖(ζ - z)⁻¹ - starRingEnd ℂ ζ * (1 - starRingEnd ℂ ζ * z)⁻¹‖ * (‖u ζ‖ * ‖h z‖)
            ≤ (‖ζ - z‖⁻¹ + ‖1 - starRingEnd ℂ ζ * z‖⁻¹) * (M * ‖h z‖) :=
              mul_le_mul htri hprod (by positivity) (by positivity)
          _ = M * ‖h z‖ * (‖ζ - z‖⁻¹ + ‖1 - starRingEnd ℂ ζ * z‖⁻¹) := by ring
      calc ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
            ‖(((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
              starRingEnd ℂ (h z)‖ₑ
          ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
              (ENNReal.ofReal M * ‖h z‖ₑ) *
                (ENNReal.ofReal ‖ζ - z‖⁻¹ + ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹) :=
            lintegral_mono_ae hpt
        _ = (ENNReal.ofReal M * ‖h z‖ₑ) *
              ((∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹) +
                ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹) := by
            have hm1 : Measurable (fun ζ : ℂ => ENNReal.ofReal ‖ζ - z‖⁻¹) :=
              ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.inv)
            have hm2 : Measurable (fun ζ : ℂ => ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹) :=
              ENNReal.measurable_ofReal.comp
                ((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.measurable.inv)
            have hm12 : Measurable (fun ζ : ℂ => ENNReal.ofReal ‖ζ - z‖⁻¹ +
                ENNReal.ofReal ‖1 - starRingEnd ℂ ζ * z‖⁻¹) := hm1.add hm2
            rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
        _ ≤ (ENNReal.ofReal M * ‖h z‖ₑ) * (ENNReal.ofReal (4 * π) + ENNReal.ofReal (12 * π)) :=
            mul_le_mul' le_rfl (add_le_add (lintegral_inv_sub_ball_le hz)
              (lintegral_inv_one_sub_conj_mul_ball_le z))
        _ = ENNReal.ofReal (16 * π * M) * ‖h z‖ₑ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show 4 * π + 12 * π = 16 * π by ring, mul_comm (ENNReal.ofReal M), mul_assoc,
              ← ENNReal.ofReal_mul hM0, mul_comm, show M * (16 * π) = 16 * π * M by ring]
    calc ∫⁻ z in Metric.ball (0 : ℂ) 1,
          ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
            ‖(((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
              starRingEnd ℂ (h z)‖ₑ
        ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (16 * π * M) * ‖h z‖ₑ :=
          setLIntegral_mono' measurableSet_ball hinner
      _ = ENNReal.ofReal (16 * π * M) * ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖h z‖ₑ :=
          lintegral_const_mul'' _ hh_int.aestronglyMeasurable.enorm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_int.2
  rw [integral_integral_swap hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ => ?_
  have hfun : (fun z : ℂ =>
      (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
        starRingEnd ℂ (h z)) =
      fun z : ℂ => u ζ *
        (((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))) *
          starRingEnd ℂ (h z)) := by
    ext z; ring
  rw [hfun, integral_const_mul, integral_disk_kernel_mul_conj_holo_eq_zero hh hh_int hζ, mul_zero]

end OMA.P_mo_443003

theorem OMA.solution : type_of% @OMA.S_mo_443003.main := by
  intro u hu_c1 ⟨M, hM⟩
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hu_c1.continuousOn.aestronglyMeasurable measurableSet_ball
  exact ⟨fun z hz => OMA.P_mo_443003.canonicalSol_eq_sub_bergmanProj hu_meas hM hz,
    fun z hz => OMA.P_mo_443003.dbar_canonicalSol hu_c1 hM hz,
    fun h hh hh_L2 => OMA.P_mo_443003.canonicalSol_orthog_bergman hu_meas hM hh hh_L2⟩

import OMAStatements.S_mo_152719
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disproof of MathOverflow 152719

We disprove the statement for `n = 1`, `μ = 1`, `α = 1 / 2` (so `2α = 1 = n` and
`m(ξ) = 1 / (1 + ‖ξ‖)` is not integrable on `ℝ`).

For any proposed bound `C : ℝ`, choose `R = exp(e * (max C 0 + 1))` and `b = π² R²`, and test on
the Gaussian `f(v) = exp(-b ‖v‖²)`:
1. `∫ ‖f(t)‖ dt = (π / b)^(1 / 2) = K`.
2. `𝓕 f(ξ) = K * exp(-‖ξ‖² / R²)`.
3. Evaluating `T f` at `0` yields
   `(T f)(0) = K * ∫ (1 + |x|)⁻¹ * exp(-x² / R²) dx ≥ K * e⁻¹ * log(1 + R) > K * C`,
   contradicting `‖(T f)(0)‖ ≤ C * ∫ ‖f‖`.
-/

namespace MO152719Disproof

open OMA.S_mo_152719 MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace

private lemma multiplier_one_half (ξ : EuclideanSpace ℝ (Fin 1)) :
    multiplier 1 1 (1 / 2) ξ = ((1 + ‖ξ‖)⁻¹ : ℝ) := by
  unfold multiplier
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h1, Real.rpow_one]

private lemma norm_toLp_fin1 (x : ℝ) :
    ‖(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x)‖ = |x| := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma real_integral_lower_bound (R : ℝ) (hR : 0 < R) :
    Real.exp (-1) * Real.log (1 + R) ≤
      ∫ x : ℝ, (1 + |x|)⁻¹ * Real.exp (-(x ^ 2 / R ^ 2)) := by
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-(1 / R ^ 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hint_g : Integrable (fun x : ℝ => (1 + |x|)⁻¹ * Real.exp (-(x ^ 2 / R ^ 2))) := by
    refine hint_exp.mono' ?_ ?_
    · have hcont1 : Continuous (fun x : ℝ => (1 + |x|)⁻¹) :=
        (continuous_const.add continuous_abs).inv₀ fun x => by
          have : 0 < 1 + |x| := by linarith [abs_nonneg x]
          exact ne_of_gt this
      have hcont2 : Continuous (fun x : ℝ => Real.exp (-(x ^ 2 / R ^ 2))) :=
        Real.continuous_exp.comp ((continuous_pow 2).div_const (R ^ 2)).neg
      exact (hcont1.mul hcont2).aestronglyMeasurable
    · filter_upwards with x
      have hpos1 : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
      have hle1 : (1 + |x|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])
      have hexp_eq : -(x ^ 2 / R ^ 2) = -(1 / R ^ 2) * x ^ 2 := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hexp_eq]
      nlinarith [Real.exp_pos (-(1 / R ^ 2) * x ^ 2)]
  have h1 : ∫ x in Set.Ioc 0 R, (1 + |x|)⁻¹ * Real.exp (-(x ^ 2 / R ^ 2)) ≤
      ∫ x : ℝ, (1 + |x|)⁻¹ * Real.exp (-(x ^ 2 / R ^ 2)) :=
    setIntegral_le_integral hint_g (Filter.Eventually.of_forall fun x => by positivity)
  have h2 : ∫ x in Set.Ioc 0 R, Real.exp (-1) * (1 + x)⁻¹ ≤
      ∫ x in Set.Ioc 0 R, (1 + |x|)⁻¹ * Real.exp (-(x ^ 2 / R ^ 2)) := by
    refine setIntegral_mono_on ?_ hint_g.integrableOn measurableSet_Ioc ?_
    · have hcont : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) (Set.Icc 0 R) := fun x hx =>
        (continuousAt_const.add continuousAt_id).inv₀
          (show (1 : ℝ) + x ≠ 0 by linarith [hx.1]) |>.continuousWithinAt
      exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (Real.exp (-1))
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hxR : x ≤ R := hx.2
      rw [abs_of_nonneg hx0, mul_comm (1 + x)⁻¹]
      have hinv_nn : 0 ≤ (1 + x)⁻¹ := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hinv_nn
      apply Real.exp_le_exp.mpr
      have hsq : x ^ 2 ≤ R ^ 2 := by nlinarith
      have hdiv : x ^ 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
      linarith
  have h3 : ∫ x in Set.Ioc 0 R, Real.exp (-1) * (1 + x)⁻¹ =
      Real.exp (-1) * Real.log (1 + R) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt hR)]
    congr 1
    have hcomp : ∫ x in (0 : ℝ)..R, (1 + x)⁻¹ = ∫ x in (1 : ℝ)..(1 + R), x⁻¹ := by
      have := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (1 : ℝ) (a := 0) (b := R)
      rwa [add_zero] at this
    rw [hcomp, integral_inv_of_pos (by norm_num) (by linarith), div_one]
  linarith

private lemma euclidean_fin1_integral_lower_bound (R : ℝ) (hR : 0 < R) :
    Real.exp (-1) * Real.log (1 + R) ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 1), (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have heq : ∫ ξ : EuclideanSpace ℝ (Fin 1), (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) =
      ∫ x : ℝ, (1 + |x|)⁻¹ * Real.exp (-(x ^ 2 / R ^ 2)) := by
    rw [← he.integral_comp e.measurableEmbedding]
    congr 1
    ext x
    have hnorm : ‖e x‖ = |x| := norm_toLp_fin1 x
    rw [hnorm, sq_abs]
  rw [heq]
  exact real_integral_lower_bound R hR

end MO152719Disproof

open scoped FourierTransform in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152719.main) := by
  intro hmain
  obtain ⟨C, hC⟩ := hmain 1 (by decide) 1 (1 / 2) (by norm_num) (by norm_num)
  let R : ℝ := Real.exp (Real.exp 1 * (max C 0 + 1))
  have hR_pos : 0 < R := Real.exp_pos _
  let b : ℝ := Real.pi ^ 2 * R ^ 2
  have hb_pos : 0 < b := by positivity
  have hbre : 0 < (b : ℂ).re := by simpa using hb_pos
  let f : EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun v => Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)
  have hf_int : MeasureTheory.Integrable f := by
    simpa [f] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hbre 0 (0 : EuclideanSpace ℝ (Fin 1))
  have hf_norm_int : ∫ t : EuclideanSpace ℝ (Fin 1), ‖f t‖ = (Real.pi / b) ^ ((1 : ℝ) / 2) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    have hrew : (fun t : EuclideanSpace ℝ (Fin 1) => ‖f t‖) =
        fun t => Real.exp (-b * ‖t‖ ^ 2) := by
      ext t
      simp only [f, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have : ((‖t‖ : ℂ) ^ 2).re = ‖t‖ ^ 2 := by norm_cast
      rw [this]
    rw [hrew, GaussianFourier.integral_rexp_neg_mul_sq_norm hb_pos, hfin]
    norm_num
  have h𝓕f : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      𝓕 f ξ = ((Real.pi / b) ^ ((1 : ℝ) / 2) : ℝ) * (Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) : ℝ) := by
    intro ξ
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    have hfg := fourier_gaussian_innerProductSpace hbre ξ
    simp only [hfin, Nat.cast_one] at hfg
    change 𝓕 f ξ = _
    rw [show f = fun v : EuclideanSpace ℝ (Fin 1) => Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) from rfl, hfg]
    congr 1
    · rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
      norm_num
    · rw [Complex.ofReal_exp]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
      simp only [b]
      push_cast
      field_simp
  let K : ℝ := (Real.pi / b) ^ ((1 : ℝ) / 2)
  have hK_pos : 0 < K := by positivity
  have hm𝓕f_eq : (fun ξ : EuclideanSpace ℝ (Fin 1) => OMA.S_mo_152719.multiplier 1 1 (1 / 2) ξ * 𝓕 f ξ) =
      fun ξ => ((K * ((1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2))) : ℝ) : ℂ) := by
    ext ξ
    rw [MO152719Disproof.multiplier_one_half, h𝓕f]
    push_cast [K]
    ring
  have hreal_int : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 1) => (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2))) := by
    let c : ℝ := 1 / R ^ 2
    have hc_pos : 0 < c := by positivity
    have hcre : 0 < (c : ℂ).re := by simpa using hc_pos
    have hgauss : MeasureTheory.Integrable
        (fun ξ : EuclideanSpace ℝ (Fin 1) => Real.exp (-c * ‖ξ‖ ^ 2)) := by
      have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hcre 0 (0 : EuclideanSpace ℝ (Fin 1))
      have hnorm_eq : (fun ξ : EuclideanSpace ℝ (Fin 1) =>
          ‖Complex.exp (-(c : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) ξ : ℂ))‖) =
          fun ξ => Real.exp (-c * ‖ξ‖ ^ 2) := by
        ext ξ
        simp only [zero_mul, add_zero, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        have : ((‖ξ‖ : ℂ) ^ 2).re = ‖ξ‖ ^ 2 := by norm_cast
        rw [this]
      rw [← hnorm_eq]
      exact hc.norm
    refine hgauss.mono' ?_ ?_
    · have hcont1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) => (1 + ‖ξ‖)⁻¹) :=
        (continuous_const.add continuous_norm).inv₀ fun ξ => by
          have : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
          exact ne_of_gt this
      have hcont2 : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) => Real.exp (-(‖ξ‖ ^ 2 / R ^ 2))) :=
        Real.continuous_exp.comp ((continuous_norm.pow 2).div_const (R ^ 2)).neg
      exact (hcont1.mul hcont2).aestronglyMeasurable
    · filter_upwards with ξ
      have hle1 : (1 + ‖ξ‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ξ])
      have hexp_eq : -(‖ξ‖ ^ 2 / R ^ 2) = -c * ‖ξ‖ ^ 2 := by simp only [c]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hexp_eq]
      nlinarith [Real.exp_pos (-c * ‖ξ‖ ^ 2)]
  have hm𝓕f_int : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 1) => OMA.S_mo_152719.multiplier 1 1 (1 / 2) ξ * 𝓕 f ξ) := by
    rw [hm𝓕f_eq]
    exact (hreal_int.const_mul K).ofReal
  have hbound := hC f hf_int hm𝓕f_int 0
  rw [hf_norm_int] at hbound
  have hval : 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 1) => OMA.S_mo_152719.multiplier 1 1 (1 / 2) ξ * 𝓕 f ξ) 0 =
      ((K * ∫ ξ : EuclideanSpace ℝ (Fin 1), (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) : ℝ) : ℂ) := by
    rw [Real.fourierInv_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rw [hm𝓕f_eq]
    change ∫ ξ : EuclideanSpace ℝ (Fin 1),
        Complex.ofRealLI (K * ((1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)))) = _
    rw [Complex.ofRealLI.integral_comp_comm, MeasureTheory.integral_const_mul]
    rfl
  rw [hval, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hint_nonneg : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin 1),
      (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) :=
    MeasureTheory.integral_nonneg fun ξ => by positivity
  rw [abs_of_nonneg (mul_nonneg (le_of_lt hK_pos) hint_nonneg)] at hbound
  have hint_le : ∫ ξ : EuclideanSpace ℝ (Fin 1),
      (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) ≤ C := by
    have : K * ∫ ξ : EuclideanSpace ℝ (Fin 1),
        (1 + ‖ξ‖)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / R ^ 2)) ≤ K * C := by
      simpa [K, mul_comm] using hbound
    exact (mul_le_mul_iff_right₀ hK_pos).mp this
  have hlow := MO152719Disproof.euclidean_fin1_integral_lower_bound R hR_pos
  have hlog : Real.exp 1 * (max C 0 + 1) < Real.log (1 + R) := by
    calc Real.exp 1 * (max C 0 + 1)
        = Real.log R := (Real.log_exp _).symm
      _ < Real.log (1 + R) := Real.log_lt_log hR_pos (by linarith)
  have hgt : max C 0 + 1 < Real.exp (-1) * Real.log (1 + R) := by
    have hmul := mul_lt_mul_of_pos_left hlog (Real.exp_pos (-1))
    have hcancel : Real.exp (-1) * (Real.exp 1 * (max C 0 + 1)) = max C 0 + 1 := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    linarith
  have hC_le : C ≤ max C 0 := le_max_left C 0
  linarith

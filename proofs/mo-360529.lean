import OMAStatements.S_mo_360529
import Mathlib

open OMA.S_mo_360529
open MeasureTheory Set Real
open scoped FourierTransform

theorem oscBound (a b w : ℝ) (hab : a < b) :
    ‖∫ v in a..b, Complex.exp (↑(-2 * π * v * w) * Complex.I)‖ ≤ (b - a + 1) * 2 / (1 + |w|) := by
  have h1 : ‖∫ v in a..b, Complex.exp (↑(-2 * π * v * w) * Complex.I)‖ ≤ b - a := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I)) (fun v _ => by
        rw [Complex.norm_exp_ofReal_mul_I])
    rw [abs_of_pos (by linarith)] at this
    linarith
  by_cases hw : |w| ≤ 1
  · have hpos : 0 < 1 + |w| := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith [abs_nonneg w]
  · push_neg at hw
    have hw0 : w ≠ 0 := by intro h; rw [h, abs_zero] at hw; linarith
    set z : ℂ := (-2 * π * w : ℝ) * Complex.I with hz
    have hzne : z ≠ 0 := by
      rw [hz]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have : (-2 * π * w : ℝ) ≠ 0 := by
        have := Real.pi_pos
        intro h
        rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h <;> linarith
        · exact hw0 h
      exact_mod_cast this
    have heq : (fun v : ℝ => Complex.exp (↑(-2 * π * v * w) * Complex.I)) =
        fun v : ℝ => Complex.exp (z * v) := by
      funext v; rw [hz]; push_cast; ring_nf
    rw [heq, integral_exp_mul_complex hzne]
    have hnz : ‖z‖ = 2 * π * |w| := by
      rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
    have hnum : ‖Complex.exp (z * b) - Complex.exp (z * a)‖ ≤ 2 := by
      have e1 : ‖Complex.exp (z * b)‖ = 1 := by
        rw [hz, show ((-2 * π * w : ℝ) : ℂ) * Complex.I * (b : ℂ) = ((-2 * π * w * b : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have e2 : ‖Complex.exp (z * a)‖ = 1 := by
        rw [hz, show ((-2 * π * w : ℝ) : ℂ) * Complex.I * (a : ℂ) = ((-2 * π * w * a : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      calc _ ≤ ‖Complex.exp (z * b)‖ + ‖Complex.exp (z * a)‖ := norm_sub_le _ _
        _ = 2 := by rw [e1, e2]; norm_num
    rw [norm_div, hnz]
    have hpi : 3 < π := Real.pi_gt_three
    have hwpos : 0 < |w| := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have step1 := mul_le_mul_of_nonneg_right hnum (by positivity : (0:ℝ) ≤ 1 + |w|)
    have hk : 0 ≤ (b - a + 1) * π - 1 := by nlinarith
    have step3 := mul_nonneg hwpos.le hk
    nlinarith

theorem termBound (a b w : ℝ) (c : ℂ) :
    ‖∫ v, Complex.exp (↑(-2 * π * v * w) * Complex.I) • (Ioc a b).indicator (fun _ => c) v‖ ≤
      ‖c‖ * ((|b - a| + 1) * 2 / (1 + |w|)) := by
  have hrw : (fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • (Ioc a b).indicator (fun _ => c) v) =
      (Ioc a b).indicator (fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • c) := by
    funext v
    by_cases hv : v ∈ Ioc a b <;> simp [hv]
  rw [hrw, integral_indicator measurableSet_Ioc, integral_smul_const, norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  rcases le_or_gt b a with hba | hab
  · rw [Ioc_eq_empty (not_lt.mpr hba), Measure.restrict_empty, integral_zero_measure, norm_zero]
    positivity
  · rw [← intervalIntegral.integral_of_le hab.le, abs_of_pos (by linarith)]
    exact oscBound a b w hab

theorem termInt (a b w : ℝ) (c : ℂ) :
    Integrable (fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • (Ioc a b).indicator (fun _ => c) v) := by
  have hrw : (fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • (Ioc a b).indicator (fun _ => c) v) =
      (Ioc a b).indicator (fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • c) := by
    funext v
    by_cases hv : v ∈ Ioc a b <;> simp [hv]
  rw [hrw]
  exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self).integrable_indicator
    measurableSet_Ioc

theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  set K := ∑ i ∈ s, ‖c i‖ * ((|b i - a i| + 1) * 2) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  have hbound : ∀ w, ‖𝓕 f w‖ ≤ K * (1 + |w|)⁻¹ := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [hf, Finset.smul_sum]
    rw [integral_finsetSum _ (fun i _ => termInt _ _ _ _)]
    calc _ ≤ ∑ i ∈ s, ‖∫ v, Complex.exp (↑(-2 * π * v * w) * Complex.I) •
            (Ioc (a i) (b i)).indicator (fun _ => c i) v‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖c i‖ * ((|b i - a i| + 1) * 2 / (1 + |w|)) :=
          Finset.sum_le_sum fun i _ => termBound _ _ _ _
      _ = K * (1 + |w|)⁻¹ := by
          rw [hK, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hfint : Integrable f := by
    have hfe : f = fun x => ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x := funext hf
    rw [hfe]
    exact integrable_finset_sum _ fun i _ =>
      ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfint
  set G : ℝ → ℝ := fun w => K * (1 + ‖w‖) ^ (-1 : ℝ) with hG
  have hp0 : (ENNReal.ofReal p) ≠ 0 := by simp; linarith
  have hGint : Integrable (fun w => ‖G w‖ ^ (ENNReal.ofReal p).toReal) := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) (by simp; linarith)).const_mul (K ^ p)
    refine h.congr (ae_of_all _ fun w => ?_)
    have hGnn : 0 ≤ G w := by simp only [hG]; positivity
    show K ^ p * (1 + ‖w‖) ^ (-p) = ‖G w‖ ^ p
    rw [Real.norm_of_nonneg hGnn]
    simp only [hG]
    rw [Real.mul_rpow hK0 (by positivity), ← Real.rpow_mul (by positivity)]
    ring_nf
  have hGmem : MemLp G (ENNReal.ofReal p) :=
    (integrable_norm_rpow_iff (by fun_prop) hp0 ENNReal.ofReal_ne_top).mp hGint
  refine hGmem.mono hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have hGnn : 0 ≤ G w := by simp only [hG]; positivity
  rw [Real.norm_of_nonneg hGnn]
  simp only [hG, Real.norm_eq_abs, Real.rpow_neg_one]
  exact hbound w

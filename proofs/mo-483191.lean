import OMAStatements.S_mo_483191
import Mathlib

open MeasureTheory Set Real
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f hfe hc hf hFT
  -- integrability of the Fourier integrand
  have hint : ∀ t : ℝ, Integrable
      (fun v : ℝ => Complex.exp (↑(-2 * π * v * t) * Complex.I) • ((f v : ℝ) : ℂ)) := by
    intro t
    refine hf.norm.mono' ?_ (ae_of_all _ fun v => ?_)
    · exact (Continuous.aestronglyMeasurable
        ((Complex.continuous_exp.comp (by fun_prop)).smul (Complex.continuous_ofReal.comp hc)))
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  -- real part formula
  have hG : ∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y, f y * Real.cos (2 * π * y * t) := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine (integral_re (hint t)).symm.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
    show (Complex.exp (↑(-2 * π * v * t) * Complex.I) • ((f v : ℝ) : ℂ)).re = _
    rw [smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (-2 * π * v * t) = -(2 * π * v * t) by ring, Real.cos_neg, mul_comm]
  -- imaginary part vanishes
  have him : ∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).im = 0 := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e0 : (∫ v : ℝ, Complex.exp (↑(-2 * π * v * t) * Complex.I) • ((f v : ℝ) : ℂ)).im
        = ∫ v : ℝ, Real.sin (-2 * π * v * t) * f v := by
      refine (integral_im (hint t)).symm.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
      show (Complex.exp (↑(-2 * π * v * t) * Complex.I) • ((f v : ℝ) : ℂ)).im = _
      rw [smul_eq_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [e0]
    have e1 := integral_neg_eq_self (fun v : ℝ => Real.sin (-2 * π * v * t) * f v) volume
    have e2 : (fun v : ℝ => Real.sin (-2 * π * -v * t) * f (-v))
        = fun v : ℝ => -(Real.sin (-2 * π * v * t) * f v) := by
      ext v
      rw [hfe v, show -2 * π * -v * t = -(-2 * π * v * t) by ring, Real.sin_neg]
      ring
    simp only [e2, integral_neg] at e1
    linarith
  -- total integral by Fourier inversion
  have hT : ∫ t, (𝓕 (fun y => (f y : ℂ)) t).re = f 0 := by
    have hc' : Continuous (fun y : ℝ => (f y : ℂ)) := Complex.continuous_ofReal.comp hc
    have h := hc'.fourierInv_fourier_eq hf.ofReal hFT
    have h0 := congrFun h 0
    rw [Real.fourierInv_eq'] at h0
    have h1 : ∫ t, 𝓕 (fun y => (f y : ℂ)) t = (f 0 : ℂ) := by simpa using h0
    have h2 := integral_re hFT
    rw [h1] at h2
    simpa using h2
  have hGint : Integrable (fun t : ℝ => (𝓕 (fun y => (f y : ℂ)) t).re) := hFT.re
  have hGeven : ∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) (-t)).re = (𝓕 (fun y => (f y : ℂ)) t).re := by
    intro t
    rw [hG, hG]
    congr 1; ext y
    rw [mul_neg, Real.cos_neg]
  have hI0 : ∫ t in Iic (0:ℝ), (𝓕 (fun y => (f y : ℂ)) t).re = f 0 / 2 := by
    have e1 := integral_comp_neg_Ioi (0:ℝ) (fun t : ℝ => (𝓕 (fun y => (f y : ℂ)) t).re)
    simp only [hGeven, neg_zero] at e1
    have e2 := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hGint
    rw [compl_Iic, e1, hT] at e2
    linarith
  -- Fubini
  have hprod : ∀ x : ℝ, Integrable (Function.uncurry fun (t y : ℝ) => f y * Real.cos (2 * π * y * t))
      ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
    intro x
    have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 x)) := by
      unfold Set.uIoc; infer_instance
    have h1 : Integrable (fun z : ℝ × ℝ => (1:ℝ) * f z.2)
        ((volume.restrict (Set.uIoc 0 x)).prod volume) := (integrable_const (1:ℝ)).mul_prod hf
    refine h1.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (Continuous.aestronglyMeasurable
        ((hc.comp continuous_snd).mul (Real.continuous_cos.comp (by fun_prop))))
    · show ‖f z.2 * Real.cos (2 * π * z.2 * z.1)‖ ≤ ‖(1:ℝ) * f z.2‖
      rw [one_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one _)
  have hI : ∀ x : ℝ, ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re
      = f 0 / 2 + ∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
    intro x
    have e3 := intervalIntegral.integral_Iic_sub_Iic (hGint.integrableOn (s := Iic 0))
      (hGint.integrableOn (s := Iic x))
    have e4 : ∫ t in (0:ℝ)..x, (𝓕 (fun y => (f y : ℂ)) t).re
        = ∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
      simp only [hG]
      rw [intervalIntegral_integral_swap (f := fun (t y : ℝ) => f y * Real.cos (2 * π * y * t))
        (hprod x)]
      congr 1; ext y
      rw [intervalIntegral.integral_const_mul]
      congr 1
      unfold OMA.S_mo_483191.sineKernel
      split_ifs with hy
      · simp [hy]
      · have hc2 : (2 * π * y) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
        rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hc2, integral_cos,
          smul_eq_mul, mul_zero, Real.sin_zero, sub_zero, div_eq_inv_mul]
    rw [hI0, e4] at e3
    linarith
  have hKneg : ∀ x : ℝ, ∫ y, f y * OMA.S_mo_483191.sineKernel (-x) y
      = -∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
    intro x
    rw [← integral_neg]
    congr 1; ext y
    unfold OMA.S_mo_483191.sineKernel
    split_ifs with hy
    · ring
    · rw [mul_neg, Real.sin_neg]; ring
  refine ⟨him, ?_⟩
  simp only [hI]
  constructor
  · intro h x hx
    have h1 := h x
    have h2 := h (-x)
    rw [hKneg] at h2
    rw [abs_le]
    constructor <;> linarith
  · intro h x
    rcases le_total 0 x with hx | hx
    · have h3 := abs_le.1 (h x hx)
      linarith [h3.1]
    · have h3 := abs_le.1 (h (-x) (by linarith))
      rw [hKneg] at h3
      linarith [h3.2]

-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fricke reflection for the logarithmic Mellin kernel

A real weight-two Fricke relation extends to the right half-plane by analytic
uniqueness. In logarithmic coordinates it gives the even kernel required for
the Mellin quadrature for 234446.a1.
-/

open Complex Filter Set
open scoped Topology

namespace LeftToSolve.BSD

/-- The right half-plane is invariant under inversion. -/
private theorem inv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

/-- The identity principle transports the real Fricke relation to complex arguments. -/
theorem fricke_weight_two_on_right_halfPlane {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hreal : ∀ t : ℝ, 0 < t → f ((t : ℂ)⁻¹) = (t : ℂ) ^ 2 * f t)
    {z : ℂ} (hz : 0 < z.re) :
    f (z⁻¹) = z ^ 2 * f z := by
  have hleft : AnalyticOnNhd ℂ (fun w : ℂ ↦ f w⁻¹) {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h
      simpa [h] using (show 0 < w.re from hw)
    exact (hf _ (inv_re_pos hw)).comp (analyticAt_id.inv hw0)
  have hright : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ 2 * f w) {w : ℂ | 0 < w.re} :=
    fun w hw ↦ (analyticAt_id.pow 2).mul (hf w hw)
  have hcast : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        continuous_ofReal.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)) (a := (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s := ({1}ᶜ : Set ℝ)) (a := (1 : ℝ))] with t ht
      simpa only [mem_compl_iff, mem_singleton_iff, ← ofReal_one, ofReal_inj] using ht
  have hpositive : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), 0 < t := Ioi_mem_nhds zero_lt_one
  have heq : ∃ᶠ w : ℂ in 𝓝[≠] 1, f w⁻¹ = w ^ 2 * f w :=
    hcast.frequently <| Eventually.frequently <|
      (hpositive.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ hreal t ht
  exact hleft.eqOn_of_preconnected_of_frequently_eq hright
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) heq hz

/-- Extend from the domain of convergence by zero to obtain a function on all of `ℂ`. -/
noncomputable def frickeMellinSecondKernel (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < (Complex.exp z).re then z ^ 2 * Complex.exp z * f (Complex.exp z) else 0

/-- The real Fricke relation gives an even logarithmic kernel. -/
theorem frickeMellinSecondKernel_even {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hreal : ∀ t : ℝ, 0 < t → f ((t : ℂ)⁻¹) = (t : ℂ) ^ 2 * f t) :
    Function.Even (frickeMellinSecondKernel f) := by
  intro z
  let w := Complex.exp z
  have hw : w ≠ 0 := Complex.exp_ne_zero z
  have hnorm := Complex.normSq_pos.mpr hw
  have hneg : Complex.exp (-z) = w⁻¹ := Complex.exp_neg z
  by_cases h : 0 < w.re
  · have h' : 0 < (Complex.exp (-z)).re := hneg.symm ▸ inv_re_pos h
    unfold frickeMellinSecondKernel
    rw [if_pos h', if_pos h, hneg, fricke_weight_two_on_right_halfPlane hf hreal h, neg_sq]
    change z ^ 2 * w⁻¹ * (w ^ 2 * f w) = z ^ 2 * w * f w
    field_simp
  · have h' : ¬0 < (Complex.exp (-z)).re := by
      rw [hneg, Complex.inv_re]
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hnorm.le)
    change ¬0 < (Complex.exp z).re at h
    simp only [frickeMellinSecondKernel, if_neg h, if_neg h']

/-- Fourier series with a scaled exponential argument. -/
noncomputable def frickeFourierSeries (a : ℕ → ℂ) (α : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, a n * Complex.exp (-(α : ℂ) * (n : ℂ) * w)

private theorem re_fourierExponent (α : ℝ) (n : ℕ) (w : ℂ) :
    (-(α : ℂ) * (n : ℂ) * w).re = -α * (n : ℝ) * w.re := by
  simp [Complex.mul_re, Complex.mul_im]

/-- On each smaller right half-plane the coefficient bound gives a summable,
uniform geometric majorant. -/
theorem analyticOnNhd_frickeFourierSeries {a : ℕ → ℂ} {α : ℝ}
    (hα : 0 < α) (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) :
    AnalyticOnNhd ℂ (frickeFourierSeries a α) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw' : 0 < w.re := hw
  let U := {z : ℂ | w.re / 2 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hwU : w ∈ U := by dsimp [U]; linarith
  let r := Real.exp (-α * (w.re / 2))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (by positivity)
  have majorant := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.mul_left (2 : ℝ)
  refine DifferentiableOn.analyticAt (s := U) ?_ (hU.mem_nhds hwU)
  refine Complex.differentiableOn_tsum_of_summable_norm majorant
    (fun n ↦ Differentiable.differentiableOn (by fun_prop)) hU (fun n z hz ↦ ?_)
  have hzr : w.re / 2 < z.re := hz
  have he : Real.exp (-α * z.re) ≤ r := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hzr.le (neg_nonpos.mpr hα.le)
  rw [norm_mul, Complex.norm_exp, re_fourierExponent α n,
    show -α * (n : ℝ) * z.re = (n : ℝ) * (-α * z.re) by ring, Real.exp_nat_mul, ← mul_assoc]
  exact mul_le_mul (ha n) (pow_le_pow_left₀ (Real.exp_pos _).le he n) (by positivity) (by positivity)

private theorem frickeFourierSeries_eq_zero_of_re_nonpos {a : ℕ → ℂ} {α : ℝ}
    (ha : ∃ᶠ n : ℕ in atTop, 1 ≤ ‖a n‖) (hα : 0 ≤ α) {w : ℂ} (hw : w.re ≤ 0) :
    frickeFourierSeries a α w = 0 := by
  unfold frickeFourierSeries
  apply tsum_eq_zero_of_not_summable
  intro hsum
  have hnorm : Tendsto (fun n : ℕ ↦ ‖a n * Complex.exp (-(α : ℂ) * (n : ℂ) * w)‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖a n * Complex.exp (-(α : ℂ) * (n : ℂ) * w)‖ < 1 :=
    hnorm.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hnsmall⟩ := (ha.and_eventually hsmall).exists
  have he : 1 ≤ Real.exp (-(α : ℂ) * (n : ℂ) * w).re := by
    rw [Real.one_le_exp_iff, re_fourierExponent α n w]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (Nat.cast_nonneg n)) hw
  rw [norm_mul, Complex.norm_exp] at hnsmall
  have hlarge : 1 ≤ ‖a n‖ * Real.exp (-(α : ℂ) * (n : ℂ) * w).re := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ _ := mul_le_mul hn he zero_le_one (norm_nonneg (a n))
  exact (not_lt_of_ge hlarge) hnsmall

/-- For the full Fourier `tsum`, infinitely many coefficients of norm at least one
make the zero extension automatic. The series fails the term test at every point
where the real part of the exponential argument is nonpositive. -/
theorem logarithmicFourierKernel_even_of_realFricke {a : ℕ → ℂ} {α : ℝ}
    (hα : 0 < α) (ha : ∃ᶠ n : ℕ in atTop, 1 ≤ ‖a n‖)
    (hbound : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    (hreal : ∀ t : ℝ, 0 < t →
      frickeFourierSeries a α ((t : ℂ)⁻¹) = (t : ℂ) ^ 2 * frickeFourierSeries a α t) :
    Function.Even (fun z : ℂ ↦ z ^ 2 * Complex.exp z * frickeFourierSeries a α (Complex.exp z)) := by
  have heq : (fun z : ℂ ↦ z ^ 2 * Complex.exp z * frickeFourierSeries a α (Complex.exp z)) =
      frickeMellinSecondKernel (frickeFourierSeries a α) := by
    funext z
    rw [frickeMellinSecondKernel]
    split_ifs with hz
    · rfl
    · rw [frickeFourierSeries_eq_zero_of_re_nonpos ha hα.le (not_lt.mp hz), mul_zero]
  rw [heq]
  exact frickeMellinSecondKernel_even (analyticOnNhd_frickeFourierSeries hα hbound) hreal

end LeftToSolve.BSD

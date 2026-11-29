import OMAStatements.S_mo_391045
import Mathlib

open OMA.S_mo_391045

namespace OMA.P391045

open intervalIntegral

theorem int_cos_pow2 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2 = Real.pi := by
  rw [integral_cos_sq]; simp

theorem int_cos_pow4 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 4 = 3 * Real.pi / 4 := by
  have h := integral_cos_pow (a := 0) (b := 2 * Real.pi) 2
  simp at h
  rw [h]; ring

theorem int_cos_pow6 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 6 = 5 * Real.pi / 8 := by
  have h := integral_cos_pow (a := 0) (b := 2 * Real.pi) 4
  simp at h
  rw [h, int_cos_pow4]; ring

theorem int_odd (k : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ k * Real.sin t = 0 := by
  have : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => -(Real.cos t ^ (k + 1)) / ((k : ℝ) + 1)) (Real.cos x ^ k * Real.sin x) x := by
    intro x _
    have h1 := (Real.hasDerivAt_cos x).pow (k + 1)
    have h2 := h1.neg.div_const ((k : ℝ) + 1)
    refine h2.congr_deriv ?_
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp
    field_simp
  rw [integral_eq_sub_of_hasDerivAt this]
  · simp
  · apply Continuous.intervalIntegrable; fun_prop

end OMA.P391045

open OMA.P391045 in
theorem OMA.solution : type_of% @OMA.S_mo_391045.main := by
  intro u hu1 hu2
  have hc : Real.cos (Real.arccos u) = u := Real.cos_arccos hu1 hu2
  set s := Real.sin (Real.arccos u) with hs
  have hs2 : s ^ 2 = 1 - u ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.arccos u)
    rw [hc] at this; linarith
  have hfun : (fun t : ℝ => Real.cos t ^ 3 * Real.cos (t - Real.arccos u) ^ 3) =
      fun t => u ^ 3 * Real.cos t ^ 6 + 3 * u * s ^ 2 * (Real.cos t ^ 4 - Real.cos t ^ 6) +
        (3 * u ^ 2 * s - s ^ 3) * (Real.cos t ^ 5 * Real.sin t) +
        s ^ 3 * (Real.cos t ^ 3 * Real.sin t) := by
    funext t
    rw [Real.cos_sub, hc]
    have e := Real.sin_sq_add_cos_sq t
    linear_combination (3 * u * s ^ 2 * Real.cos t ^ 4 + s ^ 3 * Real.cos t ^ 3 * Real.sin t) * e
  unfold G
  simp only []
  rw [hfun]
  have i6 : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 6) MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ => Real.cos t ^ 6).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 4) MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ => Real.cos t ^ 4).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 5 * Real.sin t) MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ => Real.cos t ^ 5 * Real.sin t).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 3 * Real.sin t) MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ => Real.cos t ^ 3 * Real.sin t).intervalIntegrable _ _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub i4 i6, int_cos_pow6, int_cos_pow4, int_odd 5, int_odd 3]
  · have : 3 * u * s ^ 2 * (3 * Real.pi / 4 - 5 * Real.pi / 8) = 3 * u * (1 - u ^ 2) * (Real.pi / 8) := by
      rw [hs2]; ring
    rw [this]; ring
  · exact i6.const_mul _
  · exact (i4.sub i6).const_mul _
  · exact (i6.const_mul _).add ((i4.sub i6).const_mul _)
  · exact i5.const_mul _
  · exact ((i6.const_mul _).add ((i4.sub i6).const_mul _)).add (i5.const_mul _)
  · exact i3.const_mul _

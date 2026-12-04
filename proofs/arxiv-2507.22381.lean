import OMAStatements.S_arxiv_2507_22381
import Mathlib

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  simp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set a := Real.sqrt (2 * (n : ℝ) / ω) with ha
  have hapos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := Real.sq_sqrt (by positivity)
  have hscale : ∀ u : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * (a * u) ^ 2) =
      Real.sqrt (2 * (n : ℝ) * ω) * Real.sqrt (1 - u ^ 2) := by
    intro u
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [mul_pow, ha2]
    field_simp
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun z => Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)) (c := a) hapos.ne' (a := -1) (b := 1)
  simp only [hscale, mul_neg, mul_one] at hcomp
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul] at hcomp
  have key : ∫ z in (-a)..a, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2) =
      a * (Real.sqrt (2 * (n : ℝ) * ω) * (Real.pi / 2)) := by
    rw [hcomp]
    field_simp
  rw [key]
  have hprod : a * Real.sqrt (2 * (n : ℝ) * ω) = 2 * n := by
    rw [ha, ← Real.sqrt_mul (by positivity)]
    rw [show 2 * (n : ℝ) / ω * (2 * n * ω) = (2 * n) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  calc a * (Real.sqrt (2 * (n : ℝ) * ω) * (Real.pi / 2))
      = (a * Real.sqrt (2 * (n : ℝ) * ω)) * (Real.pi / 2) := by ring
    _ = n * Real.pi := by rw [hprod]; ring

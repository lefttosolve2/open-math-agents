import OMAStatements.S_arxiv_2507_22381
import Mathlib

/-!
Substitute `z = a u`: since `ω² a² = 2 n ω`, the integrand becomes
`sqrt (2 n ω) * sqrt (1 - u²)`, and the integral of `sqrt (1 - u²)` over `[-1, 1]` is `π / 2`.
Finally `a * sqrt (2 n ω) = 2 n`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω a
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnω : (0 : ℝ) ≤ 2 * n * ω := by positivity
  have ha2 : a ^ 2 = 2 * n / ω := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hωa : ω ^ 2 * a ^ 2 = 2 * n * ω := by
    rw [ha2]
    linear_combination (2 * (n : ℝ) * ω) * (mul_inv_cancel₀ hω.ne')
  have hfun : ∀ u : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * (a * u) ^ 2)
      = Real.sqrt (2 * n * ω) * Real.sqrt (1 - u ^ 2) := by
    intro u
    rw [← Real.sqrt_mul hnω (1 - u ^ 2)]
    congr 1
    linear_combination (-(u ^ 2)) * hωa
  have h1 := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1)
    (fun z : ℝ => Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)) a
  simp only [mul_neg, mul_one, smul_eq_mul] at h1
  refine h1.symm.trans ?_
  simp only [hfun]
  have h5 := integral_sqrt_one_sub_sq
  rw [intervalIntegral.integral_const_mul, h5]
  have h2 : a * Real.sqrt (2 * n * ω) = 2 * n := by
    have h3 : (a * Real.sqrt (2 * n * ω)) ^ 2 = (2 * (n : ℝ)) ^ 2 := by
      rw [mul_pow, ha2, Real.sq_sqrt hnω]
      linear_combination (4 * (n : ℝ) ^ 2) * (mul_inv_cancel₀ hω.ne')
    have h4 : 0 ≤ a * Real.sqrt (2 * n * ω) := mul_nonneg ha0 (Real.sqrt_nonneg _)
    have h6 : (0 : ℝ) ≤ 2 * n := by positivity
    nlinarith [sq_nonneg (a * Real.sqrt (2 * n * ω) - 2 * n), mul_nonneg h4 h6]
  rw [← mul_assoc, h2]
  ring

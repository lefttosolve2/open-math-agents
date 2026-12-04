import OMAStatements.S_arxiv_2507_22381

open OMA.S_arxiv_2507_22381

namespace OMA.P_arxiv_2507_22381
end OMA.P_arxiv_2507_22381

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  intro a
  have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : (∫ z in (-a)..a, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)) =
      a • ∫ t in (-1 : ℝ)..1, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * (a * t) ^ 2) := by
    have := intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (fun z => Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)) a
    simpa using this.symm
  rw [h1]
  have h2 : ∀ t : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * (a * t) ^ 2) =
      Real.sqrt (2 * n * ω) * Real.sqrt (1 - t ^ 2) := by
    intro t
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [mul_pow, ha2]
    field_simp
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul]
  have hs2 : Real.sqrt (2 * n * ω) ^ 2 = 2 * (n : ℝ) * ω := Real.sq_sqrt (by positivity)
  have h3 : a * Real.sqrt (2 * n * ω) = 2 * n := by
    rw [← Real.sqrt_sq (mul_nonneg ha0 (Real.sqrt_nonneg _)), mul_pow, ha2, hs2]
    rw [show 2 * (n : ℝ) / ω * (2 * n * ω) = (2 * (n : ℝ)) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [← mul_assoc, h3]
  ring

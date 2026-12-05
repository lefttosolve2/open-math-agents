import OMAStatements.S_mse_2077269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2077269.main := by
  have key : ∀ n : ℕ, 2 * (n : ℝ) + 1 ≤ (∏ k ∈ Finset.range n, ((2 * k + 2 : ℝ) / (2 * k + 1))) ^ 2 ∧
      (∏ k ∈ Finset.range n, ((2 * k + 2 : ℝ) / (2 * k + 1))) ^ 2 ≤ 4 * (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_pow]
      push_cast
      have h1 : 2 * (n : ℝ) + 3 ≤ (2 * n + 1) * ((2 * n + 2) / (2 * n + 1)) ^ 2 := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : (4 * (n : ℝ) + 1) * ((2 * n + 2) / (2 * n + 1)) ^ 2 ≤ 4 * n + 5 := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have hr : 0 ≤ ((2 * (n : ℝ) + 2) / (2 * n + 1)) ^ 2 := sq_nonneg _
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right ih.1 hr]
      · nlinarith [mul_le_mul_of_nonneg_right ih.2 hr]
  obtain ⟨lo, hi⟩ := key 500
  have hP : 0 ≤ ∏ k ∈ Finset.range 500, ((2 * k + 2 : ℝ) / (2 * k + 1)) :=
    Finset.prod_nonneg fun k _ => by positivity
  norm_num at lo hi
  constructor
  · rw [Real.sqrt_lt' (by nlinarith)]
    linarith
  · nlinarith

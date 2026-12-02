import OMAStatements.S_mse_789078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_789078.main := by
  have term : ∀ k : ℕ, Real.sqrt (1 + 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 2) ^ 2) =
      1 + 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have e : 1 + 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 2) ^ 2 =
        (1 + 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) ^ 2 := by
      field_simp
      ring
    rw [e]
    apply Real.sqrt_sq
    have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range N, Real.sqrt (1 + 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 2) ^ 2) =
      (N : ℝ) + 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, term N]
      push_cast
      have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((N : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
  rw [key 2010]
  norm_num

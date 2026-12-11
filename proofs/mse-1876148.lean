import OMAStatements.S_mse_1876148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1876148.main := by
  have step : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + k + 1) =
      ∑ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + k + 1) + 1 / (2 * (n : ℝ) + 1) + 1 / (2 * (n : ℝ) + 2) - 1 / ((n : ℝ) + 1) := by
    intro n
    have e1 : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n : ℝ) + k + 1) =
        ∑ k ∈ Finset.range n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + k + 1) + 1 / ((n : ℝ) + 1) := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        push_cast
        ring
      · simp
    have e2 : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n : ℝ) + k + 1) =
        ∑ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + k + 1) + 1 / (2 * (n : ℝ) + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      ring
    have e3 : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + k + 1) =
        ∑ k ∈ Finset.range n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + k + 1) + 1 / (2 * (n : ℝ) + 2) := by
      rw [Finset.sum_range_succ]
      congr 1
      push_cast
      ring
    linarith [e1, e2, e3]
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, step k]
    have d1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have d2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have d3 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have e : (1 : ℝ) / (4 * (((k + 1 : ℕ) : ℝ)) ^ 2 - 2 * ((k + 1 : ℕ) : ℝ)) =
        1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 2) - 1 / ((k : ℝ) + 1) := by
      have d4 : (4 * ((k : ℝ) + 1) ^ 2 - 2 * ((k : ℝ) + 1)) = (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by ring
      push_cast
      rw [d4]
      first | (field_simp; ring) | field_simp
    rw [e]
    ring

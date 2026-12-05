import OMAStatements.S_mse_207675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_207675.main := by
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
  have main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + k + 1) ≤ 25 / 36 - 1 / (4 * (n : ℝ) + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ]
    | succ n hn ih =>
      rw [step n]
      have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have ineq : 1 / (2 * (n : ℝ) + 1) + 1 / (2 * (n : ℝ) + 2) - 1 / ((n : ℝ) + 1) ≤
          1 / (4 * (n : ℝ) + 1) - 1 / (4 * ((n : ℝ) + 1) + 1) := by
        rw [← sub_nonneg]
        have d1 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
        have d2 : (4 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
        have d3 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        have d4 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
        have d5 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have id : 1 / (4 * (n : ℝ) + 1) - 1 / (4 * ((n : ℝ) + 1) + 1) -
            (1 / (2 * (n : ℝ) + 1) + 1 / (2 * (n : ℝ) + 2) - 1 / ((n : ℝ) + 1)) =
            3 / (2 * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 5) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          field_simp
          ring
        rw [id]
        positivity
      push_cast
      linarith [ih, ineq]
  intro n hn
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h
  · norm_num [Finset.sum_range_succ]
  · have := main n h
    have hp : 0 < 1 / (4 * (n : ℝ) + 1) := by positivity
    linarith

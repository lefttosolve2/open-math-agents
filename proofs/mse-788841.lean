import OMAStatements.S_mse_788841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_788841.main := by
  intro a1 d ha hd m hm
  have hd' : d = -2 * a1 / 39 := by linarith
  have S : ∀ j : ℕ, ∑ k ∈ Finset.range j, (a1 + (k : ℝ) * d) = j * a1 + d * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [S, S, hd']
  push_cast
  nlinarith [mul_nonneg ha.le (sq_nonneg ((m : ℝ) - 20))]

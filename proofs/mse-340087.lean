import OMAStatements.S_mse_340087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_340087.main := by
  have key : ∀ n : ℕ, Finset.sum (Finset.range n) (fun i : ℕ => (3 : ℝ) / 4 ^ (i + 1)) = 1 - 1 / 4 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  intro n
  rw [key n]
  have h : (0 : ℝ) < 1 / 4 ^ n := by positivity
  linarith

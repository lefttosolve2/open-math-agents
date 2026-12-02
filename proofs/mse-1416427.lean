import OMAStatements.S_mse_1416427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1416427.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [ih, hn]

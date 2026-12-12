import OMAStatements.S_mse_1700363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1700363.main := by
  intro a h0 hs n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, Finset.sum_range_succ, Nat.factorial_succ]
    push_cast
    have hk : ((k : ℚ) + 1) * (1 / ((k : ℚ) + 1)) = 1 := by field_simp
    linear_combination (-(Nat.factorial k : ℚ)) * hk

import OMAStatements.S_mse_971936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_971936.main := by
  intro a h0 h n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h (n + 1) (by omega), Nat.add_sub_cancel, ih, Finset.sum_range_succ, Nat.factorial_succ]
    have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinv : (n.factorial : ℚ) * (1 / (n.factorial : ℚ)) = 1 := by field_simp
    push_cast
    linear_combination (-((n : ℚ) + 1)) * hinv

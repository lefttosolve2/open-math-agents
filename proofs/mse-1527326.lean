import OMAStatements.S_mse_1527326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1527326.main := by
  constructor
  · intro f h0 h n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [h (n + 1) (by omega), Nat.add_sub_cancel, ih]
      push_cast
      ring
  · intro g h0 h1 h k
    induction k with
    | zero => simp [h0, h1]
    | succ k ih =>
      constructor
      · rw [h (2 * (k + 1)) (by omega), show 2 * (k + 1) - 2 = 2 * k by omega, ih.1, mul_zero]
      · rw [h (2 * (k + 1) + 1) (by omega), show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, ih.2, pow_succ]
        ring

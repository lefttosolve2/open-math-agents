import OMAStatements.S_mse_1128524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1128524.main := by
  intro m n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_right (1 + m) ih
    nlinarith [h, Nat.zero_le (m * m * k)]

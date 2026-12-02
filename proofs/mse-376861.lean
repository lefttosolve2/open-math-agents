import OMAStatements.S_mse_376861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_376861.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have e : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [e]
    omega

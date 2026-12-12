import OMAStatements.S_mse_2115633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2115633.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨t, ht⟩ : Odd ((7 : ℤ) ^ k) := Odd.pow ⟨3, by norm_num⟩
    rw [pow_succ, pow_succ]
    omega

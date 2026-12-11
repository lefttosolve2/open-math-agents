import OMAStatements.S_mse_1076573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1076573.main := by
  intro n d hn hd1 hd9 h
  have h16 : n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
    have hh : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : n % 16 <;> simp [pow_two, Nat.mul_mod, hr]
  have h5 : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
    have hh : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : n % 5 <;> simp [pow_two, Nat.mul_mod, hr]
  generalize n ^ 2 = m at h h16 h5
  interval_cases d <;> omega

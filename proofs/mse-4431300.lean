import OMAStatements.S_mse_4431300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4431300.main := by
  intro n h
  rw [Nat.odd_iff] at h
  have h20 := Nat.pow_mod n 2 20
  have hr : n % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize n % 20 = r at h20 hr
  generalize n ^ 2 = m at h h20 ⊢
  interval_cases r <;> norm_num at h20 <;> omega

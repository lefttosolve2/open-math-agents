import OMAStatements.S_mse_2230179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2230179.main := by
  intro x y hx hy h
  have hx3 : x < 10 := by
    by_contra hc
    have : 10 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : 1 ≤ y ^ 3 := Nat.one_le_pow _ _ hy
    omega
  have hy3 : y < 10 := by
    by_contra hc
    have : 10 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx
    omega
  interval_cases x <;> interval_cases y <;> omega

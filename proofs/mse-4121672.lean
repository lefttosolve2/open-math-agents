import OMAStatements.S_mse_4121672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4121672.main := by
  intro x y
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have hx : x % 3 = x % 9 % 3 := (Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 9)).symm
  have hy : y % 3 = y % 9 % 3 := (Nat.mod_mod_of_dvd y (by norm_num : 3 ∣ 9)).symm
  rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, hx, hy]
  have hr := Nat.mod_lt x (show 9 > 0 by norm_num)
  have hs := Nat.mod_lt y (show 9 > 0 by norm_num)
  generalize x % 9 = r at hr ⊢
  generalize y % 9 = s at hs ⊢
  interval_cases r <;> interval_cases s <;> decide

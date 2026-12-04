import OMAStatements.S_mse_1289564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1289564.main := by
  intro x y h
  have hc : y ^ 3 % 7 = 0 ∨ y ^ 3 % 7 = 1 ∨ y ^ 3 % 7 = 6 := by
    have h2 := (Int.mod_modEq y 7).symm.pow 3
    unfold Int.ModEq at h2
    rw [h2]
    have h0 : 0 ≤ y % 7 := Int.emod_nonneg y (by norm_num)
    have h1 : y % 7 < 7 := Int.emod_lt_of_pos y (by norm_num)
    generalize y % 7 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  rw [← h] at hc
  generalize x ^ 3 = X at hc
  omega

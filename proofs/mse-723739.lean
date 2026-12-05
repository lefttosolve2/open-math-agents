import OMAStatements.S_mse_723739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_723739.main := by
  intro a b h
  have ha0 := Int.emod_nonneg a (by norm_num : (7 : ℤ) ≠ 0)
  have ha1 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 7)
  have hb0 := Int.emod_nonneg b (by norm_num : (7 : ℤ) ≠ 0)
  have hb1 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 7)
  have hm : (a ^ 2 + b ^ 2) % 7 = ((a % 7) ^ 2 + (b % 7) ^ 2) % 7 :=
    ((Int.mod_modEq a 7).symm.pow 2).add ((Int.mod_modEq b 7).symm.pow 2)
  rw [Int.dvd_iff_emod_eq_zero, hm] at h
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  generalize a % 7 = r at ha0 ha1 h ⊢
  generalize b % 7 = s at hb0 hb1 h ⊢
  interval_cases r <;> interval_cases s <;> revert h <;> norm_num

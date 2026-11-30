import OMAStatements.S_mo_374305
import Mathlib

/-! g_1, ..., g_5 = 2, 5, 37, 577, 14401 are prime; g_6 = 518401 = 13 · 39877, g_7 = 25401601 = 101 · 251501 and
g_8 = 1625702401 = 17 · 95629553 are not. -/

theorem OMA.solution : type_of% @OMA.S_mo_374305.main := by
  intro k hk1 hk8
  interval_cases k
  · rw [show Nat.factorial 1 = 1 from rfl]; norm_num
  · rw [show Nat.factorial 2 = 2 from rfl]; norm_num
  · rw [show Nat.factorial 3 = 6 from rfl]; norm_num
  · rw [show Nat.factorial 4 = 24 from rfl]; norm_num
  · rw [show Nat.factorial 5 = 120 from rfl]; norm_num
  · rw [show Nat.factorial 6 = 720 from rfl]; norm_num
  · rw [show Nat.factorial 7 = 5040 from rfl]; norm_num
  · rw [show Nat.factorial 8 = 40320 from rfl]; norm_num

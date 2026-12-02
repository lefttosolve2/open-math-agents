import OMAStatements.S_mse_1320012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1320012.main := by
  rintro ⟨p, a, hp, h⟩
  have ha : a ≤ 54 := by nlinarith
  have hp' : p = 5777 - 2 * a ^ 2 := by omega
  subst hp'
  interval_cases a <;> norm_num at hp

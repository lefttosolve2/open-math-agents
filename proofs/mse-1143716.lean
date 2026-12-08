import OMAStatements.S_mse_1143716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1143716.main := by
  intro a b
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl : b = 20 - a := by omega
    have ha : a ≤ 20 := by omega
    revert h2
    interval_cases a <;> norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

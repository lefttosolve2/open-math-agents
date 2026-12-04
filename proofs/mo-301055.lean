import OMAStatements.S_mo_301055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  rintro K _ _ k hK x ⟨a, rfl⟩
  by_cases h : a = 0
  · subst h
    simp
  · have h1 := FiniteField.pow_card_sub_one_eq_one a h
    rw [hK] at h1
    have e : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    rw [e] at h1
    calc ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 2) * a ^ 2 := by ring
      _ = a ^ 2 := by rw [h1, one_mul]

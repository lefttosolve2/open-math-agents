import OMAStatements.S_mo_301055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hk x hx
  obtain ⟨a, rfl⟩ := hx
  by_cases ha : a = 0
  · subst ha
    simp
  · have h := FiniteField.pow_card_sub_one_eq_one a ha
    rw [hk] at h
    have e : ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 3 - 1) * a ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [e, h, one_mul]

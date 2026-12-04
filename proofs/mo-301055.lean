import OMAStatements.S_mo_301055
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hcard x ⟨a, ha⟩
  subst ha
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hpow : a ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha0
    rw [hcard] at hpow
    have h4k2 : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    rw [h4k2] at hpow
    calc ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 2) * a ^ 2 := by ring
      _ = 1 * a ^ 2 := by rw [hpow]
      _ = a ^ 2 := one_mul _

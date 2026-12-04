import OMAStatements.S_mo_301055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k h x hx
  obtain ⟨a, rfl⟩ := hx
  by_cases ha : a = 0
  · simp [ha]
  · have hcard : Fintype.card K - 1 = 4 * k + 2 := by omega
    have ha_pow : a ^ (Fintype.card K - 1) = 1 := by
      exact FiniteField.pow_card_sub_one_eq_one a ha
    have ha_pow' : a ^ (4 * k + 2) = 1 := by simpa [hcard] using ha_pow
    have hxpow : (a ^ 2) ^ (2 * k + 1) = 1 := by
      rw [← pow_mul]
      convert ha_pow' using 1 <;> ring
    calc
      ((a ^ 2) ^ (k + 1)) ^ 2 = (a ^ 2) ^ (2 * (k + 1)) := by
        rw [← pow_mul]
        congr 1 <;> omega
      _ = (a ^ 2) ^ (2 * k + 1) * (a ^ 2) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_add]
        grind
      _ = a ^ 2 := by rw [hxpow, one_mul]

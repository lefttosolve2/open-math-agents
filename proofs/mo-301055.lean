import OMAStatements.S_mo_301055
import Mathlib

/-!
Write x = a^2. If a = 0 both sides vanish. Otherwise a^(4k+2) = a^(q-1) = 1
by Fermat's little theorem in the finite field, and
((a^2)^(k+1))^2 = a^(4k+2) * a^2 = a^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hK x hx
  obtain ⟨a, rfl⟩ := hx
  by_cases ha : a = 0
  · subst ha
    simp
  · have h1 := FiniteField.pow_card_sub_one_eq_one a ha
    have h2 : Fintype.card K - 1 = 4 * k + 2 := by omega
    rw [h2] at h1
    calc ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 2) * a ^ 2 := by ring
      _ = a ^ 2 := by rw [h1, one_mul]

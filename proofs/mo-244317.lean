import OMAStatements.S_mo_244317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr a
  letI : Fact p.Prime := ⟨hp⟩
  induction a using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    intro hlt
    by_cases h : q = 2
    · subst q
      norm_cast
      apply (FiniteField.isSquare_two_iff).2
      simp [ZMod.card, h8]
    · letI : Fact q.Prime := ⟨hq⟩
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := q) (by omega) h).2
      rw [← ZMod.natCast_mod, hr q hq h hlt]
      simp
  | mul a b ia ib =>
    intro h
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [Nat.cast_mul]
    exact (ia (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h)).mul (ib (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) h))

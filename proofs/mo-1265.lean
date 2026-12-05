import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : 2 * k + 1 < m := by
    rcases Nat.lt_or_ge (2 * k + 1) m with h | h
    · exact h
    · exfalso
      nlinarith [Nat.mul_le_mul h h]
  have h2 : m < 2 * k + 2 := by
    rcases Nat.lt_or_ge m (2 * k + 2) with h | h
    · exact h
    · exfalso
      nlinarith [Nat.mul_le_mul h h]
  omega

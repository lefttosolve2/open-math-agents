import OMAStatements.S_mse_4031201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4031201.main := by
  intro n hn ⟨a, ha⟩ ⟨b, hb⟩
  subst ha
  have h1 : a < b := by
    by_contra h
    have h' := Nat.mul_le_mul (not_lt.mp h) (not_lt.mp h)
    linarith
  have h2 : b < a + 2 := by
    by_contra h
    have h' := Nat.mul_le_mul (not_lt.mp h) (not_lt.mp h)
    have e : (a + 2) * (a + 2) = a * a + 4 * a + 4 := by ring
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simp at hn
      · exact h0
    linarith
  have h3 : b = a + 1 := by omega
  subst h3
  have e : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
  have h4 : 2 * a + 1 = 4 := by linarith
  omega

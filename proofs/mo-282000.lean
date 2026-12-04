import OMAStatements.S_mo_282000
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        exact ⟨0, 1, c, d, by simp, by simp, by simp, by simp⟩
      · have hc : c = 0 := by
          have : b * c = 0 := by rw [← h]; ring
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' hb
          · exact h'
        subst hc
        exact ⟨b, d, 0, 1, by simp, by simp, by simp, by simp⟩
    · exact ⟨1, c/a, a, b, by simp, by simp, by field_simp, by field_simp; linear_combination h⟩
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring

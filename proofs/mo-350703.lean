import OMAStatements.S_mo_350703
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h10 : a*c = 0 := by linear_combination h 1 0
  have h01 : b*d = 0 := by linear_combination h 0 1
  have hs : a*d + b*c = 1 := by linear_combination h 1 1 - h 1 0 - h 0 1
  rcases mul_eq_zero.mp h10 with ha | hc
  · subst ha
    have hbc : b*c = 1 := by linarith
    rcases mul_eq_zero.mp h01 with hb | hd
    · subst hb; simp at hbc
    · exact Or.inr ⟨rfl, hd, hbc⟩
  · subst hc
    have had : a*d = 1 := by linarith
    rcases mul_eq_zero.mp h01 with hb | hd
    · exact Or.inl ⟨hb, rfl, had⟩
    · subst hd; simp at had

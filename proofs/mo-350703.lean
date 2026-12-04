import OMAStatements.S_mo_350703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have hac : a * c = 0 := by linear_combination h 1 0
  have hbd : b * d = 0 := by linear_combination h 0 1
  have h4 : a * d + b * c = 1 := by linear_combination h 1 1 - hac - hbd
  rcases mul_eq_zero.mp hac with ha | hc
  · right
    subst ha
    have hbc : b * c = 1 := by linear_combination h4
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hbc
    exact ⟨rfl, (mul_eq_zero.mp hbd).resolve_left hb, hbc⟩
  · left
    subst hc
    have had : a * d = 1 := by linear_combination h4
    have hd : d ≠ 0 := by
      rintro rfl
      simp at had
    exact ⟨(mul_eq_zero.mp hbd).resolve_right hd, rfl, had⟩

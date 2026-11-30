import OMAStatements.S_mo_132409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132409.main := by
  intro a b c
  constructor
  · rintro rfl
    refine ⟨min_le_left _ _, min_le_right _ _, ?_⟩
    rcases le_total a (a + b) with h | h
    · left; rw [min_eq_left h]
    · right; rw [min_eq_right h]
  · rintro ⟨h1, h2, h3 | h3⟩
    · rw [h3]; exact min_eq_left (h3 ▸ h2)
    · rw [h3]; exact min_eq_right (h3 ▸ h1)

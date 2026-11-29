import OMAStatements.S_mo_230490
import Mathlib

open OMA.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · rintro rfl
    have hx : x ≠ 0 := by
      rintro rfl
      simp at ha
    exact ⟨hx, by field_simp⟩
  · rintro ⟨hx, rfl⟩
    field_simp

import OMAStatements.S_mo_230490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
      exact ha h.symm
    exact ⟨hx, by rw [← h]; field_simp⟩
  · rintro ⟨hx, rfl⟩
    field_simp

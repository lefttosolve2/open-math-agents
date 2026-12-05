import OMAStatements.S_mse_3911295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3911295.main := by
  rintro a ⟨p, hp⟩ ⟨r, hr⟩
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  · have ha' : a ≠ 0 := ha
    refine ⟨r ^ 3 / p ^ 5, ?_⟩
    push_cast
    rw [← hp, ← hr]
    first
      | (field_simp; ring)
      | field_simp

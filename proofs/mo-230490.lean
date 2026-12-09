import OMAStatements.S_mo_230490
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
      exact ha h.symm
    refine ⟨hx, ?_⟩
    rw [eq_div_iff hx, mul_comm]; exact h
  · rintro ⟨hx, hy⟩
    rw [hy]; field_simp

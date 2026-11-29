import OMAStatements.S_mo_230490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact ha h.symm
    exact ⟨hx, (eq_div_iff hx).mpr (by rw [mul_comm]; exact h)⟩
  · rintro ⟨hx, rfl⟩
    field_simp

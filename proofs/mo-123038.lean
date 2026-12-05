import OMAStatements.S_mo_123038
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hd : 1 - x^2 - y^2 ≠ 0 := by linarith
  have hs : 1 + (x^2 + y^2)/(1-x^2-y^2) = 1/(1-x^2-y^2) := by
    field_simp [hd]
    <;> ring
  rw [hs]
  field_simp [hd]
  <;> ring

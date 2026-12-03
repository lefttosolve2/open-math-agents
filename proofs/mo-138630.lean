import OMAStatements.S_mo_138630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu1
  have h1 : (1 - u) ≠ 0 := by linarith
  have h2 : u ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · field_simp
    ring

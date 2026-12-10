import OMAStatements.S_mo_172405
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  have := Set.mul_mem_mul (Set.mul_mem_mul ha (Set.inv_mem_inv.mpr ha)) ha
  simpa using this

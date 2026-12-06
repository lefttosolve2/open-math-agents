import OMAStatements.S_mo_118616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f hf g
  have := hf g⁻¹
  simpa only [mul_comm] using this

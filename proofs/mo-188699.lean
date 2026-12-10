import OMAStatements.S_mo_188699
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨a, ha⟩ := hf (Equiv.swap 0 1)
  obtain ⟨b, hb⟩ := hf (Equiv.swap 1 2)
  have := congrArg f (mul_comm a b)
  rw [map_mul, map_mul, ha, hb] at this
  revert this; decide

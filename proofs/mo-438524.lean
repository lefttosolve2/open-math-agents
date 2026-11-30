import OMAStatements.S_mo_438524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  haveI := ZMod.isCyclic_units_prime hp
  exact IsCyclic.exists_generator

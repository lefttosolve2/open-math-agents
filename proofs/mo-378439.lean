import OMAStatements.S_mo_378439
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_378439.main := by
  intro x y
  constructor
  · simp [OMA.S_mo_378439.u]
  constructor <;> simp [OMA.S_mo_378439.u]

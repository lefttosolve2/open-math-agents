import OMAStatements.S_mo_232308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232308.main := by
  intro p _ a ha
  exact ZMod.euler_criterion (p := p) ha

import OMAStatements.S_mo_318757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by

  intro E _ _ J L q hq hL hJ v hv
  by_contra h
  have h1 := hq v
  have h2 := hq (J v)
  have e1 : q v = 0 := by linarith
  have e2 : q (J v) = 0 := by linarith
  exact hv (hJ v ((hL v).mp e1) ((hL (J v)).mp e2))

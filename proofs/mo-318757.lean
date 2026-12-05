import OMAStatements.S_mo_318757
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hL hJ v hv
  by_contra hcon
  have h3 := not_lt.mp hcon
  have h1 := hq v
  have h2 := hq (J v)
  have hv0 : q v = 0 := by linarith
  have hJ0 : q (J v) = 0 := by linarith
  exact hv (hJ v ((hL v).mp hv0) ((hL (J v)).mp hJ0))

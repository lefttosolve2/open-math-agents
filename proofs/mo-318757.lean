import OMAStatements.S_mo_318757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hzero htr v hv
  have hqv := hq v
  have hqJv := hq (J v)
  by_contra hnot
  have hsum : q v + q (J v) ≤ 0 := le_of_not_gt hnot
  have hzv : q v = 0 := by linarith
  have hzJv : q (J v) = 0 := by linarith
  exact hv (htr v ((hzero v).mp hzv) ((hzero (J v)).mp hzJv))

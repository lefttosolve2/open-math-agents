import OMAStatements.S_mo_318757
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq0 hqL hJ v hv
  by_contra h
  push_neg at h
  have h1 : q v = 0 := by linarith [hq0 v, hq0 (J v)]
  have h2 : q (J v) = 0 := by linarith [hq0 v, hq0 (J v)]
  exact hv (hJ v ((hqL v).mp h1) ((hqL (J v)).mp h2))

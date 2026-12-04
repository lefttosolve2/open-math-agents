import OMAStatements.S_mo_430934
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  constructor
  · intro a b s t u v
    simp [OMA.S_mo_430934.hankel, Matrix.det_fin_three]
    ring
  · simp [OMA.S_mo_430934.hankel, Matrix.det_fin_three]

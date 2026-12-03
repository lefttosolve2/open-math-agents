import OMAStatements.S_mo_430934

open OMA.S_mo_430934 in
theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  constructor
  · intro a b s t u v
    simp [hankel, Matrix.det_fin_three]
    ring
  · simp [hankel, Matrix.det_fin_three]

import OMAStatements.S_mo_301361

open OMA.S_mo_301361 in
theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  constructor
  · rw [Matrix.det_unique]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, boundary]
  · decide

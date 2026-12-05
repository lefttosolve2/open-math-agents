import OMAStatements.S_mo_301361

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  refine ⟨?_, by decide⟩
  simp [Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_three, OMA.S_mo_301361.boundary]

import OMAStatements.S_mo_297758

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

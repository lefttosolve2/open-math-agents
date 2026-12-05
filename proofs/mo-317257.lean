import OMAStatements.S_mo_317257

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.neg_apply] <;>
    fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_317257.L, OMA.S_mo_317257.Λ, OMA.S_mo_317257.H] <;> norm_num

import OMAStatements.S_mo_150238

open OMA.S_mo_150238

theorem OMA.solution : type_of% @OMA.S_mo_150238.main :=
  ⟨fun t => by refine ⟨?_, ?_, rfl⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply],
    fun b => ⟨|b| + 1, by positivity, by change -(|b| + 1) < b; linarith [neg_abs_le b]⟩⟩

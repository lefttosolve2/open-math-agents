import OMAStatements.S_mo_91183

open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  have key : ∀ a b : ℝ, (a * Real.sqrt 3) * (b * Real.sqrt 3) = a * b * 3 := fun a b => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
  refine ⟨![((1 : ℝ), (0 : ℝ)), (2, 5), (2, 7)], ![1/3, 2/3, 2/3], ![1, 2, 2], 3, 1,
    ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff] <;> norm_num at h
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  · intro i
    fin_cases i <;> simp [column] <;> norm_num
  · norm_num [loss, column, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  · simp only [loss, Fin.sum_univ_three, key]
    norm_num [column, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]

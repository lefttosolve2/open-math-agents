import OMAStatements.S_mo_91183

open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  let x : Fin 3 → ℝ × ℝ := ![(3, 0), (4, 1), (0, 1)]
  let u : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
  let z : Fin 3 → ℝ := ![3, 4, 0]
  have hz : loss (column x) z = 0 := by
    norm_num [loss, Fin.sum_univ_three, Matrix.cons_val_two, column, x, z]
  refine ⟨x, u, z, 15, 1, ?_, by norm_num, ?_, by norm_num, ?_, hz, ?_⟩
  · intro i j h
    have hfirst := congrArg (fun p : ℝ × ℝ => p.1) h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x] at hfirst
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, u]
  · intro i
    fin_cases i <;> norm_num [column, x, u]
  · have hsqrt : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hmul (a b : ℝ) : (a * Real.sqrt 15) * (b * Real.sqrt 15) = a * b * 15 := by
      calc
        (a * Real.sqrt 15) * (b * Real.sqrt 15) = a * b * (Real.sqrt 15) ^ 2 := by ring
        _ = a * b * 15 := by rw [hsqrt]
    rw [hz]
    simp only [loss, hmul]
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two, column, x, u]

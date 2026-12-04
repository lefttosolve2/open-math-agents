import OMAStatements.S_mo_237490

open Matrix OMA.S_mo_237490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro h
  let d : Fin 2 → ℝ := ![2,3]
  let a : Fin 2 → ℂ := ![1,-1]
  let b : Fin 2 → ℂ := ![-1,1]
  let U := diagonal a
  let V := diagonal b
  have hd (j : Fin 2) : 1 < d j := by fin_cases j <;> norm_num [d]
  have hU : U * U.conjTranspose = 1 := by
    rw [show U.conjTranspose = U from by ext i j; fin_cases i <;> fin_cases j <;> simp [U,a]]
    change diagonal a * diagonal a = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [a]
  have hV : V * V.conjTranspose = 1 := by
    rw [show V.conjTranspose = V from by ext i j; fin_cases i <;> fin_cases j <;> simp [V,b]]
    change diagonal b * diagonal b = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [b]
  have he : U.charpoly = V.charpoly := by
    simp only [U,V,Matrix.charpoly_diagonal, Fin.prod_univ_two, a,b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    apply mul_comm
  have hh := h 2 d hd U V hU hV he
  have ht : (weighted d U).trace = (weighted d V).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,hh]
  have hreal := congrArg Complex.re ht
  norm_num [Matrix.trace, Fin.sum_univ_two, weighted, U, V, a,b,d] at hreal

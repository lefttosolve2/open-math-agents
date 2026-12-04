import OMAStatements.S_mo_237490

-- Problem: Eigenvalues of the imaginary part of the Symplectic action on Siegel upper half plane
-- Upstream: formal-conjectures statements/mo-237490.lean:0 (declaration OMA.S_mo_237490.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation: n = 2, d = (2, 3), U = diag(1, i), V = diag(i, 1).
-- U and V are unitary with the same characteristic polynomial, but
-- weighted d U = diag(1/2, 3i) and weighted d V = diag(2i, 1/3) have different traces.

open OMA.S_mo_237490 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro h
  have hU : (Matrix.diagonal ![1, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
      (Matrix.diagonal ![1, Complex.I]).conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hV : (Matrix.diagonal ![Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      (Matrix.diagonal ![Complex.I, 1]).conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hchar : (Matrix.diagonal ![1, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (Matrix.diagonal ![Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [mul_comm]
  have hd : ∀ j : Fin 2, 1 < (![2, 3] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j <;> norm_num
  have key := h 2 ![2, 3] hd _ _ hU hV hchar
  have htr : (weighted ![2, 3] (Matrix.diagonal ![1, Complex.I])).trace =
      (weighted ![2, 3] (Matrix.diagonal ![Complex.I, 1])).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, key]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
  have him := congrArg Complex.im htr
  simp [weighted] at him

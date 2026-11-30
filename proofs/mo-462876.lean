import OMAStatements.S_mo_462876

open OMA.S_mo_462876

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · simp [A, Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    rw [show Polynomial.C (2:ℚ) = (2:Polynomial ℚ) by exact map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2]
    ring
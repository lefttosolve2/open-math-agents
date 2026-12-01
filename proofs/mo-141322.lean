import OMAStatements.S_mo_141322

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · have e : Matrix.scalar (Fin 3) x - OMA.S_mo_141322.M 3 a
        = !![x, -a, 0; -a, x, -a ^ 2; 0, -a ^ 2, x] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar_apply]
    rw [e, Matrix.det_fin_three]
    simp
    ring
  · have e : Matrix.scalar (Fin 4) x - OMA.S_mo_141322.M 4 a
        = !![x, -a, 0, 0; -a, x, -a ^ 2, 0; 0, -a ^ 2, x, -a ^ 2; 0, 0, -a ^ 2, x] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar_apply]
    rw [e, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
    ring

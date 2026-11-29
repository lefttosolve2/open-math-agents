import OMAStatements.S_mo_407341

open OMA.S_mo_407341

theorem OMA.solution : type_of% @OMA.S_mo_407341.main := by
  intro a
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · simp [S, Matrix.det_fin_two, h]
  constructor
  · simp [T, Matrix.det_fin_two, h]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring_nf <;> simp [Complex.I_sq]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two, h]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, T, Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring_nf <;> simp [Complex.I_sq]
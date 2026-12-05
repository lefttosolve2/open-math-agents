import OMAStatements.S_mo_365106

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · intro h
    have hh := congrFun (congrFun h 3) 0
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at hh
    change (1 : ℚ) = 0 at hh
    norm_num at hh
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
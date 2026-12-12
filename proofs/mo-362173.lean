import OMAStatements.S_mo_362173

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  constructor
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | linear_combination h | linear_combination -h | ring1

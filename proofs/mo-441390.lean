import OMAStatements.S_mo_441390

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h ha hb
  dsimp only
  constructor
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  constructor
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> nlinarith
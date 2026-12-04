import OMAStatements.S_mo_441390

-- Problem: mo-441390
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2 A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp [A, B, Binv, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [A, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination (-2)*h1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

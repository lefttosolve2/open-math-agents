import OMAStatements.S_mo_441390

-- Proof against a statement another account has sent (pull request 157440); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441390.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h hA hB A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp only [A, B, Binv, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  · simp only [A, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    linear_combination (-2 : ℝ) * hA
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

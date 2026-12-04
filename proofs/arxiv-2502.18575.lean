import OMAStatements.S_arxiv_2502_18575

open OMA.S_arxiv_2502_18575

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s q H₂ H₃
  have hq : 0 ≤ q := sq_nonneg s
  have h1 : (1 + q) ≠ 0 := by positivity
  have h2 : (1 + q + q ^ 2) ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff h1]
    simp only [H₂, q, fundamentalGenerator, pow_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.diagonal_apply]
    simp
    ring
  · rw [div_eq_iff h2]
    simp only [H₃, q, adjointGenerator, pow_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.diagonal_apply]
    simp
    ring

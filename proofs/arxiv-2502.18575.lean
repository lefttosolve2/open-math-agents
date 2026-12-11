import OMAStatements.S_arxiv_2502_18575

open OMA.S_arxiv_2502_18575 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  dsimp only
  constructor <;> rw [div_eq_iff (by positivity)] <;> simp [Matrix.trace, Matrix.diag, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, fundamentalGenerator, adjointGenerator] <;> ring

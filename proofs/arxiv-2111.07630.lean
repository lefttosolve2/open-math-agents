import OMAStatements.S_arxiv_2111_07630

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu hub
  simp [dotProduct, Fin.sum_univ_three, cross_apply] at *
  constructor <;>
  linear_combination (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hu +
    (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hub

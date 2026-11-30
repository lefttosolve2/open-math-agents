import OMAStatements.S_arxiv_2610_27814

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rLeft r rRight z l k ha hb h1 h2 t
  unfold OMA.S_arxiv_2610_27814.companion OMA.S_arxiv_2610_27814.cubic
  linear_combination
    ((r - 2 * z) * t +
      ((k + l + (2 * rLeft + 4 * r) / a - (4 * r + 2 * rRight) / b) / 2) * t ^ 2) * h1 +
    (3 * (z + r) * t ^ 2) * h2

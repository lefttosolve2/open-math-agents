import OMAStatements.S_arxiv_1901_03451

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge h_diag h_tour h_indeg _ h_out
  have h2 := h_indeg 2
  have h3 := h_indeg 3
  have h6 := h_indeg 6
  simp only [Fin.sum_univ_seven, Fin.isValue] at h2 h3 h6
  have hd2 := h_diag 2
  have hd3 := h_diag 3
  have hd6 := h_diag 6
  have ht23 := h_tour 2 3 (by decide)
  have ht26 := h_tour 2 6 (by decide)
  have ht36 := h_tour 3 6 (by decide)
  have ho2 := h_out 2 (by decide)
  have ho3 := h_out 3 (by decide)
  have ho6 := h_out 6 (by decide)
  simp only [Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({4, 5} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7) ∉ ({5} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7) ∉ ({3, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7) ∉ ({6} : Finset (Fin 7))),
    Finset.sum_singleton]
  omega

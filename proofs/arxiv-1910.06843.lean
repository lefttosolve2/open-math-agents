import OMAStatements.S_arxiv_1910_06843

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext p
  simp only [Set.mem_preimage, OMA.S_arxiv_1910_06843.withRectangle, Set.mem_setOf_eq,
    Prod.fst_swap, Prod.snd_swap, YoungDiagram.mem_transpose, Prod.swap_prod_mk]
  tauto

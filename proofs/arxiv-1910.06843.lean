import OMAStatements.S_arxiv_1910_06843

open OMA.S_arxiv_1910_06843 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Prod.swap_prod_mk, withRectangle, Set.mem_setOf_eq,
    YoungDiagram.mem_transpose]
  tauto

import OMAStatements.S_arxiv_2503_08975

open OMA.S_arxiv_2503_08975

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_08975.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_iff_ne]
    decide
  · decide
  · decide

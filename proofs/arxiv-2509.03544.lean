import OMAStatements.S_arxiv_2509_03544

-- Credit: @cjchaffin
-- The filtered set has 220 elements, not 160.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  decide +kernel

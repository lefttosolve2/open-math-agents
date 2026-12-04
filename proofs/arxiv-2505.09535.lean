import OMAStatements.S_arxiv_2505_09535

-- Problem: arxiv-2505.09535
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  simp only [OMA.S_arxiv_2505_09535.hyperbolicPairing, OMA.S_arxiv_2505_09535.tubeLift, OMA.S_arxiv_2505_09535.conjugate, OMA.S_arxiv_2505_09535.complexPairing]
  apply Complex.ext <;> simp [hB z.2 z.1] <;> ring

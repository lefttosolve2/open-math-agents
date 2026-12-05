import OMAStatements.S_arxiv_2302_08142

-- Problem: arxiv-2302.08142
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08142.main := by
  intro K _
  constructor
  · have hs : Function.Surjective (OMA.S_arxiv_2302_08142.pointEvaluation K 0) := by
      intro w
      refine ⟨⟨OMA.S_arxiv_2302_08142.quadricMatrixLinear K ![0,0,w 0,0,0,-w 1,w 2,0,0,0], ⟨_, rfl⟩⟩, ?_⟩
      funext i
      fin_cases i <;> simp [OMA.S_arxiv_2302_08142.pointEvaluation, OMA.S_arxiv_2302_08142.quadricMatrixLinear, OMA.S_arxiv_2302_08142.quadricMatrix]
    rw [(LinearMap.quotKerEquivRange (OMA.S_arxiv_2302_08142.pointEvaluation K 0)).finrank_eq, LinearMap.range_eq_top.2 hs,
      finrank_top]
    simp
  · have hs : Function.Surjective (OMA.S_arxiv_2302_08142.pairEvaluation K) := by
      rintro ⟨a, b⟩
      refine ⟨⟨OMA.S_arxiv_2302_08142.quadricMatrixLinear K ![0,-b 1,a 0,0,-b 0,-a 1,a 2,0,b 2,0], ⟨_, rfl⟩⟩, ?_⟩
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · fin_cases i <;> simp [OMA.S_arxiv_2302_08142.pairEvaluation, OMA.S_arxiv_2302_08142.pointEvaluation, OMA.S_arxiv_2302_08142.quadricMatrixLinear, OMA.S_arxiv_2302_08142.quadricMatrix]
      · fin_cases i <;> simp [OMA.S_arxiv_2302_08142.pairEvaluation, OMA.S_arxiv_2302_08142.pointEvaluation, OMA.S_arxiv_2302_08142.quadricMatrixLinear, OMA.S_arxiv_2302_08142.quadricMatrix]
    rw [(LinearMap.quotKerEquivRange (OMA.S_arxiv_2302_08142.pairEvaluation K)).finrank_eq, LinearMap.range_eq_top.2 hs,
      finrank_top]
    simp

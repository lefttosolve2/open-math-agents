import OMAStatements.S_arxiv_2302_08142

open OMA.S_arxiv_2302_08142

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08142.main := by
  intro K _
  have hpair : Function.Surjective (pairEvaluation K) := by
    rintro ⟨x,y⟩
    let v : Fin 10 → K := ![0, -y 1, x 0, 0, -y 0, -x 1, x 2, 0, y 2, 0]
    let M : quadricLie K := ⟨quadricMatrixLinear K v, ⟨v, rfl⟩⟩
    refine ⟨M, Prod.ext ?_ ?_⟩
    all_goals
      funext i
      fin_cases i <;> simp [pairEvaluation, pointEvaluation, M, quadricMatrixLinear, quadricMatrix, v]
  have hpoint : Function.Surjective (pointEvaluation K 0) := by
    intro x
    obtain ⟨M, hM⟩ := hpair (x, 0)
    exact ⟨M, congrArg Prod.fst hM⟩
  have e₁ := (LinearMap.quotKerEquivOfSurjective (pointEvaluation K 0) hpoint).finrank_eq
  have e₂ := (LinearMap.quotKerEquivOfSurjective (pairEvaluation K) hpair).finrank_eq
  exact ⟨by simpa using e₁, by simpa [Module.finrank_prod] using e₂⟩

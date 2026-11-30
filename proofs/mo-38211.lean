import OMAStatements.S_mo_38211

theorem OMA.solution : type_of% @OMA.S_mo_38211.main := by
  apply Set.infinite_of_forall_exists_gt
  intro t
  let x := 2 * t ^ 2 + 6 * t + 3
  refine ⟨(x + 1) ^ 2, ?_, ?_⟩
  · change OMA.S_mo_38211.IsSumTwoSquares ((x + 1) ^ 2) ∧
      OMA.S_mo_38211.IsSumTwoSquares ((x + 1) ^ 2 + 1) ∧
      OMA.S_mo_38211.IsSumTwoSquares ((x + 1) ^ 2 + 2)
    refine ⟨⟨x + 1, 0, by simp⟩, ⟨x + 1, 1, by simp⟩, ⟨x, 2 * t + 3, ?_⟩⟩
    dsimp [x]
    ring
  · dsimp [x]
    nlinarith

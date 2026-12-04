import OMAStatements.S_mo_351734

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hdeg : (minpoly F α).natDegree =
      Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) :=
    (IntermediateField.adjoin.finrank hint).symm
  have hdvd : (minpoly F α).natDegree ∣ Module.finrank F E := by
    rw [hdeg]
    exact ⟨Module.finrank (IntermediateField.adjoin F ({α} : Set E)) E,
      (Module.finrank_mul_finrank F (IntermediateField.adjoin F ({α} : Set E)) E).symm⟩
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  exact ⟨Nat.le_of_dvd hpos hdvd, hdvd⟩

import OMAStatements.S_mo_221131

theorem OMA.solution : type_of% @OMA.S_mo_221131.main := by
  intro S _ v w x y _ hxy
  change (v ≤ x ∧ y ≤ w) ↔ Set.Icc x y ⊆ Set.Icc v w
  exact (Set.Icc_subset_Icc_iff hxy).symm

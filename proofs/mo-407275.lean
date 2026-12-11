import OMAStatements.S_mo_407275

theorem OMA.solution : type_of% @OMA.S_mo_407275.main := fun C S _ _ _ _ _ _ hne ⟨Φ⟩ => by
  have h := Φ.preimage_boundary (by simp)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty] at h
  exact Set.not_nonempty_empty (h ▸ hne)

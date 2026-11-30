import OMAStatements.S_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G inst hreg
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_cast at h
  obtain ⟨k, hk⟩ : Even (3 * n) := by
    refine ⟨G.edgeFinset.card, ?_⟩
    omega
  refine ⟨n / 2, ?_⟩
  omega
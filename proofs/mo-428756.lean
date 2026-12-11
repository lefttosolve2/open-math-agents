import OMAStatements.S_mo_428756

theorem OMA.solution : type_of% @OMA.S_mo_428756.main := fun σ hσ y g hg =>
  ⟨⟨g * σ, by rwa [MulAction.mem_stabilizer_iff, mul_smul]⟩, fun h => (by rw [mul_inv_rev, mul_assoc g σ, hσ]; group : g * σ * h * (g * σ)⁻¹ = g * h * g⁻¹).symm⟩

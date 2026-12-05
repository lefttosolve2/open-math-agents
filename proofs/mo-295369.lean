import OMAStatements.S_mo_295369

open scoped ContinuousMap Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  have : (𝓤 Bool).IsCountablyGenerated := by
    rw [DiscreteUniformity.eq_principal_setRelId]
    infer_instance
  infer_instance

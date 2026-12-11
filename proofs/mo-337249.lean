import OMAStatements.S_mo_337249

theorem OMA.solution : type_of% @OMA.S_mo_337249.main := fun V _ _ _ B hB ℓ =>
  ⟨hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm ℓ), fun v => by
    rw [← hB.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]⟩

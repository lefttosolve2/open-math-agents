import OMAStatements.S_mo_372590

open TensorProduct Module in
theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, _, hB⟩
    exact ⟨((LinearEquiv.ofBijective B hB).rTensor M).trans (Invertible.linearEquiv R M)⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, ?_, Invertible.bijective_curry e⟩
    intro x y
    change e (x ⊗ₜ[R] y) = e (y ⊗ₜ[R] x)
    exact congrArg e (Invertible.tmul_comm ..)

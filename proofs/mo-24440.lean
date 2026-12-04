import OMAStatements.S_mo_24440

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  intro E _ _ _ n T hT hdim
  refine ⟨hT.eigenvectorBasis hdim, hT.eigenvalues hdim, fun i => ?_⟩
  simpa using hT.apply_eigenvectorBasis hdim i

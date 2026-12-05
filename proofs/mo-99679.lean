import OMAStatements.S_mo_99679

theorem OMA.solution : type_of% @OMA.S_mo_99679.main := by
  intro R S M _ _ _ _ _ _ hS hM
  let := hS
  let := hM
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

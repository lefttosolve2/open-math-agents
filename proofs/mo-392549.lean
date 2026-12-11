import OMAStatements.S_mo_392549

open AlgebraicGeometry in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := fun h =>
  let ⟨f, _⟩ := h ∅ (Scheme.emptyTo _) inferInstance inferInstance inferInstance inferInstance fun _ _ _ _ _ _ x => isEmptyElim x
  isEmptyElim (f (IsLocalRing.closedPoint ℚ))

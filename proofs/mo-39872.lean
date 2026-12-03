import OMAStatements.S_mo_39872

-- Credit: @Oceanswave

/-!
Every principal ideal domain is Noetherian (hence a `WfDvdMonoid`) and has irreducible elements
coinciding with prime elements, giving `UniqueFactorizationMonoid R` via
`PrincipalIdealRing.to_uniqueFactorizationMonoid`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_39872.main := by
  intro R _ _ _
  exact PrincipalIdealRing.to_uniqueFactorizationMonoid

import OMAStatements.S_mo_96346

open OMA.S_mo_96346

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  letI : r.IsRightAdjoint := ⟨l, ⟨adj⟩⟩
  constructor
  · intro h
    let F := r ⋙ G
    let hunit : F ⋙ 𝟭 D ⟶ F ⋙ (l ⋙ r) := Functor.whiskerLeft F adj.unit
    haveI : IsIso hunit := by
      haveI : ∀ X, IsIso (hunit.app X) := h
      exact NatIso.isIso_of_isIso_app hunit
    let e : F ≅ (F ⋙ l) ⋙ r :=
      (Functor.rightUnitor F).symm ≪≫ asIso hunit ≪≫ (Functor.associator F l r).symm
    haveI : PreservesFiniteLimits ((F ⋙ l) ⋙ r) := preservesFiniteLimits_of_natIso e
    exact preservesFiniteLimits_of_reflects_of_preserves (F ⋙ l) r
  · intro hl
    letI : PreservesFiniteLimits l := hl
    infer_instance

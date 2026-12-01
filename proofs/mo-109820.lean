import OMAStatements.S_mo_109820

open OMA.S_mo_109820

theorem OMA.solution : type_of% @OMA.S_mo_109820.main := by
  intro s
  let C : CategoryTheory.Category.{0} GroupSubset :=
    { Hom := fun A B => {f : A.carrier → B.carrier // Preserves s f}
      id := fun _ => ⟨id, fun _ _ _ h => h⟩
      comp := fun f g =>
        ⟨g.val ∘ f.val, fun sign x y h =>
          g.property sign (f.val ∘ x) (f.val ∘ y) (f.property sign x y h)⟩
      id_comp := fun _ => Subtype.ext rfl
      comp_id := fun _ => Subtype.ext rfl
      assoc := fun _ _ _ => Subtype.ext rfl }
  exact ⟨C, fun _ _ => Equiv.refl _, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

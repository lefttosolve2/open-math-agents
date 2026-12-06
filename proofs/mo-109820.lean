import OMAStatements.S_mo_109820

open OMA.S_mo_109820 in
theorem OMA.solution : type_of% @OMA.S_mo_109820.main := by
  intro s
  refine ⟨{ Hom := fun A B => {f : A.carrier → B.carrier // Preserves s f}
            id := fun A => ⟨id, fun _ _ _ h => h⟩
            comp := fun f g => ⟨g.1 ∘ f.1, fun sign x y h => g.2 sign _ _ (f.2 sign x y h)⟩
            id_comp := fun _ => rfl
            comp_id := fun _ => rfl
            assoc := fun _ _ _ => rfl },
          fun _ _ => Equiv.refl _, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

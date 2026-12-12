import OMAStatements.S_mo_414822

open OMA.S_mo_414822

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  have hcomp : ∀ (X Y : C) (f : X ⟶ Y) (a : (i : I) → Y ⟶ K i),
      Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by
    intro X Y f a
    apply Pi.hom_ext
    intro i
    simp
  have hid : Pi.lift (Pi.π K) = 𝟙 (∏ᶜ K) := by
    apply Pi.hom_ext
    intro i
    simp
  refine ⟨{
    toFun := fun t => t.val _ (Pi.π K)
    invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, ?_⟩
    left_inv := ?_
    right_inv := ?_ }, ?_, ?_⟩
  · intro X Y f a
    dsimp only
    rw [hcomp, op_comp, Functor.map_comp_apply]
  · intro t
    apply Subtype.ext
    funext X a
    show H.map (Pi.lift a).op (t.val _ (Pi.π K)) = t.val X a
    rw [← t.property]
    have ha : (fun i => Pi.lift a ≫ Pi.π K i) = a := funext fun i => Pi.lift_π a i
    rw [ha]
  · intro c
    show H.map (Pi.lift (Pi.π K)).op c = c
    rw [hid, op_id, Functor.map_id_apply]
  · intro t
    rfl
  · intro c X a
    rfl

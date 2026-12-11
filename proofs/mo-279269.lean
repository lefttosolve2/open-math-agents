import OMAStatements.S_mo_279269

open CategoryTheory OMA.S_mo_279269

theorem OMA.solution : type_of% @OMA.S_mo_279269.main := by
  intro C _ D _ W L _ E
  have hiso : ∀ {A B : C}, Relation.EqvGen (fun U V : C => ∃ f : U ⟶ V, W f) A B →
      Nonempty (L.obj A ≅ L.obj B) := by
    intro A B h
    induction h with
    | rel _ _ h =>
      obtain ⟨f, hf⟩ := h
      have : IsIso (L.map f) := Localization.inverts L W f hf
      exact ⟨asIso (L.map f)⟩
    | refl _ => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact ⟨ih.some.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩
  let iso : ∀ X : OperadModels L W E, L.obj E ≅ L.obj X.model.val := fun X => (hiso X.model.property).some
  let baseObj : OperadModels L W E := ⟨⟨E, Relation.EqvGen.refl E⟩⟩
  let inv : OperadModels L W E ⥤ BaseModel (L.obj E) :=
    { obj := fun _ => ()
      map := fun {X Y} f => (iso X).trans (f.trans (iso Y).symm)
      map_id := fun X => Iso.ext (by change (iso X).hom ≫ 𝟙 _ ≫ (iso X).inv = 𝟙 _; simp)
      map_comp := fun {X Y Z} f g => Iso.ext (by
        change (iso X).hom ≫ (f.hom ≫ g.hom) ≫ (iso Z).inv =
          ((iso X).hom ≫ f.hom ≫ (iso Y).inv) ≫ ((iso Y).hom ≫ g.hom ≫ (iso Z).inv)
        simp) }
  let eqv : BaseModel (L.obj E) ≌ OperadModels L W E :=
    { functor := includeModel L W E
      inverse := inv
      unitIso := NatIso.ofComponents
        (fun _ => { hom := (iso baseObj).symm
                    inv := iso baseObj
                    hom_inv_id := Iso.ext (by change (iso baseObj).inv ≫ (iso baseObj).hom = 𝟙 _; simp)
                    inv_hom_id := Iso.ext (by change (iso baseObj).hom ≫ (iso baseObj).inv = 𝟙 _; simp) })
        (fun {X Y} f => Iso.ext (by
          change f.hom ≫ (iso baseObj).inv = (iso baseObj).inv ≫ (iso baseObj).hom ≫ f.hom ≫ (iso baseObj).inv
          simp))
      counitIso := NatIso.ofComponents
        (fun X => { hom := iso X
                    inv := (iso X).symm
                    hom_inv_id := Iso.ext (by change (iso X).hom ≫ (iso X).inv = 𝟙 _; simp)
                    inv_hom_id := Iso.ext (by change (iso X).inv ≫ (iso X).hom = 𝟙 _; simp) })
        (fun {X Y} f => Iso.ext (by
          change ((iso X).hom ≫ f.hom ≫ (iso Y).inv) ≫ (iso Y).hom = (iso X).hom ≫ f.hom
          simp))
      functor_unitIso_comp := fun _ => Iso.ext (by
        change (iso baseObj).inv ≫ (iso baseObj).hom = 𝟙 _
        simp) }
  exact eqv.isEquivalence_functor

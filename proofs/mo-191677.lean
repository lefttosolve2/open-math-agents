import OMAStatements.S_mo_191677

open CategoryTheory Opposite

namespace OMA.S_mo_191677

private abbrev Presheaf := Typeᵒᵖ ⥤ Type

private def retract : Presheaf ⥤ Type where
  obj F := F.obj (op PUnit) × F.obj (op PEmpty)
  map η := TypeCat.ofHom fun p => (η.app (op PUnit) p.1, η.app (op PEmpty) p.2)
  map_id _ := by
    apply TypeCat.homEquiv.injective
    funext x
    rfl
  map_comp _ _ := by
    apply TypeCat.homEquiv.injective
    funext x
    rfl

private def retract_iso_obj (X : Type) : (yoneda ⋙ retract).obj X ≅ X where
  hom := TypeCat.ofHom fun p => (show PUnit ⟶ X from p.1) PUnit.unit
  inv := TypeCat.ofHom fun x =>
    (TypeCat.ofHom (fun _ : PUnit => x), TypeCat.ofHom (fun e : PEmpty => e.elim))
  hom_inv_id := by
    apply TypeCat.homEquiv.injective
    funext p
    apply Prod.ext
    · apply TypeCat.homEquiv.injective
      funext t
      cases t
      rfl
    · apply TypeCat.homEquiv.injective
      funext t
      exact t.elim
  inv_hom_id := rfl

private def retract_iso : yoneda ⋙ retract ≅ 𝟭 Type :=
  NatIso.ofComponents retract_iso_obj (by
    intro X Y f
    apply TypeCat.homEquiv.injective
    funext p
    rfl)

private def constBool : Presheaf := (Functor.const Typeᵒᵖ).obj Bool

private def atOne (η : constBool ⟶ yoneda.obj Bool) (b : Bool) : Bool :=
  (show PUnit ⟶ Bool from η.app (op PUnit) b) PUnit.unit

private lemma determined_atOne (η : constBool ⟶ yoneda.obj Bool)
    (X : Typeᵒᵖ) (b : Bool) (x : X.unop) : (show X.unop ⟶ Bool from η.app X b) x = atOne η b := by
  let f : PUnit ⟶ X.unop := TypeCat.ofHom fun _ => x
  have h := η.naturality f.op
  have he := congrArg (fun g : constBool.obj X ⟶ (yoneda.obj Bool).obj (op PUnit) =>
    (show PUnit ⟶ Bool from g b) PUnit.unit) h
  exact he.symm

private lemma atOne_injective : Function.Injective atOne := by
  intro η θ h
  apply NatTrans.ext
  funext X
  apply TypeCat.homEquiv.injective
  funext b
  change η.app X b = θ.app X b
  apply TypeCat.homEquiv.injective
  funext x
  exact (determined_atOne η X b x).trans ((congrFun h b).trans (determined_atOne θ X b x).symm)

end OMA.S_mo_191677

open OMA.S_mo_191677 in
theorem OMA.solution : type_of% @OMA.S_mo_191677.main := by
  refine ⟨retract, ⟨retract_iso⟩, ?_⟩
  rintro ⟨adj⟩
  let f : ((Bool × Bool) → Bool) → (Bool → Bool) := fun g =>
    atOne (adj.homEquiv constBool Bool (TypeCat.homEquiv.symm g))
  have hf : Function.Injective f := atOne_injective.comp
    ((adj.homEquiv constBool Bool).injective.comp TypeCat.homEquiv.symm.injective)
  have hc := Fintype.card_le_of_injective f hf
  norm_num [Fintype.card_fun] at hc

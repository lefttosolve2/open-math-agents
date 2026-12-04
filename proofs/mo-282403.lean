import OMAStatements.S_mo_282403

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403

namespace OMA.X_mo_282403

private def componentsEquiv {C : Type*} [Category C] (D : C ⥤ Type*) :
    CategoryTheory.ConnectedComponents D.Elements ≃ D.ColimitType := by
  let φ (u : D.Elements) := D.ιColimitType u.1 u.2
  have he {u v : D.Elements} (f : u ⟶ v) : φ u = φ v :=
    Quot.sound (show D.ColimitTypeRel ⟨u.1,u.2⟩ ⟨v.1,v.2⟩ from ⟨f.val,f.property.symm⟩)
  refine {
    toFun := Quotient.lift (s := Zigzag.setoid D.Elements) φ ?_
    invFun := Quot.lift (fun u => CategoryTheory.ConnectedComponents.mk (D.elementsMk u.1 u.2)) ?_
    left_inv := ?_
    right_inv := ?_ }
  · intro u v h
    change Zigzag u v at h
    induction h with
    | refl => rfl
    | tail _ hf ih =>
      exact ih.trans (hf.elim (fun ⟨f⟩ => he f) (fun ⟨f⟩ => (he f).symm))
  · intro u v h
    obtain ⟨f,hf⟩ := h
    exact @Quotient.sound _ (Zigzag.setoid D.Elements) _ _ (Zigzag.of_hom
      (CategoryOfElements.homMk (D.elementsMk u.1 u.2) (D.elementsMk v.1 v.2) f hf.symm))
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    cases x
    rfl
  · intro q
    refine Quot.inductionOn q fun x => ?_
    cases x
    rfl

end OMA.X_mo_282403

open OMA.X_mo_282403

theorem OMA.solution : type_of% @OMA.S_mo_282403.main := by
  intro J _ F
  let D := diagram F
  letI : HasColimit D := ⟨⟨Types.cowedge F,Types.cowedgeIsColimit F⟩⟩
  let iso := IsColimit.coconePointUniqueUpToIso (colimit.isColimit D) (Types.cowedgeIsColimit F)
  let e := (componentsEquiv D).trans ((Types.colimitEquivColimitType D).symm.trans iso.toEquiv)
  refine ⟨e,fun j x => ?_⟩
  change iso.hom ((Types.colimitEquivColimitType D).symm (Quot.mk _ ⟨.right j,x⟩)) = _
  have hh := Types.colimitEquivColimitType_symm_apply D (WalkingMultispan.right j)
    (show D.obj (WalkingMultispan.right j) from x)
  refine (congrArg (fun t => iso.hom t) hh).trans ?_
  exact ConcreteCategory.congr_hom
    (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D) (Types.cowedgeIsColimit F)
      (.right j)) x

import OMAStatements.S_mo_498383
import Mathlib
open CategoryTheory

private def transportHom {A : Type*} [Category A] [Preadditive A] {W X Y Z : A}
    (a : W ≅ X) (b : Y ≅ Z) : (W ⟶ Y) ≃+ (X ⟶ Z) where
  toEquiv := a.homCongr b
  map_add' f g := by
    change a.inv ≫ (f + g) ≫ b.hom = _
    simp [Iso.homCongr, Preadditive.add_comp, Preadditive.comp_add]

theorem OMA.solution : type_of% @OMA.S_mo_498383.main := by
  intro C D _ _ _ _ _ _ _ _ F G adj L R _ _ derivedAdj hL hR hcompat d c i
  let X := (DerivedCategory.singleFunctor D 0).obj d
  let Y := (DerivedCategory.singleFunctor C 0).obj c
  let S := shiftFunctor (DerivedCategory C) (i : ℤ)
  let T := shiftFunctor (DerivedCategory D) (i : ℤ)
  let a : L.obj X ≅ (DerivedCategory.singleFunctor C 0).obj (F.obj d) := hL.app d
  let b : R.obj (S.obj Y) ≅ T.obj ((DerivedCategory.singleFunctor D 0).obj (G.obj c)) :=
    ((R.commShiftIso (i : ℤ)).app Y) ≪≫ T.mapIso (hR.app c)
  exact ⟨Abelian.Ext.homAddEquiv.trans ((transportHom a.symm (Iso.refl (S.obj Y))).trans
    ((derivedAdj.homAddEquiv X (S.obj Y)).trans
      ((transportHom (Iso.refl X) b).trans Abelian.Ext.homAddEquiv.symm)))⟩

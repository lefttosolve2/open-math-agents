import Mathlib
/-! # A finitely generated ring as the limit of a category of finite rings?
https://mathoverflow.net/questions/321336 -/
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace OMA.S_mo_321336
def P (R : CommRingCat) : Prop := Finite R ∨ ∃ (J : Type) (_ : SmallCategory J) (D : J ⥤ CommRingCat) (_ : ∀ j, Finite (D.obj j)) (s : Cone D), Nonempty (IsLimit s) ∧ Nonempty (R ≅ s.pt)
abbrev C := ObjectProperty.FullSubcategory P
noncomputable def F (A : Type) [CommRing A] : C ⥤ Type where
  obj R := TensorProduct ℤ A R.obj
  map f := TypeCat.ofHom (Algebra.TensorProduct.map (AlgHom.id ℤ A) (f.hom.hom.toIntAlgHom)).toFun
  map_id _ := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul => simp
    | add x y hx hy => simp_all
  map_comp _ _ := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul => simp
    | add x y hx hy => simp_all
theorem main : ∀ (A : Type) [CommRing A] [Algebra.FiniteType ℤ A], Nonempty (A ≃ (F A ⟶ F A)) := by sorry
end OMA.S_mo_321336

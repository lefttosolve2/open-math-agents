import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Category.Cat

/-!
# A generalization of the Spanier-Whitehead construction

Source: https://mathoverflow.net/questions/207014

Let `Cat_E` be the category (and 2-category) of small categories equipped with an endofunctor
`(C, S)`. Consider two full subcategories of `Cat_E`:
1. pairs `(C, S)` admitting an endofunctor `F : C ⥤ C` with `F ⊣ S` and `S ⊣ F`
   (Frobenius adjunctions);
2. pairs `(C, S)` admitting endofunctors `F G : C ⥤ C` with `F ⊣ S` and `S ⊣ G`
   (both a left and a right adjoint).

Are these two full subcategories reflective in `Cat_E` (either 1-categorically for strict
endofunctor-preserving functors `S ⋙ H = H ⋙ T`, or 2-categorically / bireflectively for
pseudomorphisms `(H, S ⋙ H ≅ H ⋙ T)` and coherent 2-cells)?
-/

namespace OMA.S_mo_207014

open CategoryTheory

universe u

/-- An object of `Cat_E`: a small category `cat` equipped with an endofunctor `endo`. -/
structure CatE : Type (u + 1) where
  /-- The underlying small category. -/
  cat : Cat.{u, u}
  /-- The distinguished endofunctor on `cat`. -/
  endo : cat ⥤ cat

/-- The strict 1-category structure on `Cat_E`, whose morphisms `(C, S) ⟶ (D, T)` are functors
`H : C ⥤ D` satisfying `S ⋙ H = H ⋙ T`. -/
instance instCategoryCatE : Category.{u} CatE.{u} where
  Hom X Y := { H : X.cat ⥤ Y.cat // X.endo ⋙ H = H ⋙ Y.endo }
  id X := ⟨𝟭 X.cat, (Functor.comp_id X.endo).trans (Functor.id_comp X.endo).symm⟩
  comp {X Y Z} f g := ⟨f.1 ⋙ g.1,
    (Functor.assoc X.endo f.1 g.1).symm.trans
      ((congrArg (· ⋙ g.1) f.2).trans
        ((Functor.assoc f.1 Y.endo g.1).trans
          ((congrArg (f.1 ⋙ ·) g.2).trans (Functor.assoc f.1 g.1 Z.endo).symm)))⟩
  id_comp _ := Subtype.ext (Functor.id_comp _)
  comp_id _ := Subtype.ext (Functor.comp_id _)
  assoc _ _ _ := Subtype.ext (Functor.assoc _ _ _)

/-- A pseudomorphism `(C, S) → (D, T)` in the 2-category `Cat_E`: a functor `H : C ⥤ D` equipped
with a natural isomorphism `comm : S ⋙ H ≅ H ⋙ T`. -/
structure PseudoHom (X Y : CatE.{u}) : Type u where
  /-- The underlying functor. -/
  functor : X.cat ⥤ Y.cat
  /-- The witnessing natural isomorphism `X.endo ⋙ functor ≅ functor ⋙ Y.endo`. -/
  comm : X.endo ⋙ functor ≅ functor ⋙ Y.endo

/-- Composition of pseudomorphisms in the 2-category `Cat_E`. -/
def PseudoHom.comp {X Y Z : CatE.{u}} (f : PseudoHom X Y) (g : PseudoHom Y Z) : PseudoHom X Z where
  functor := f.functor ⋙ g.functor
  comm := (Functor.associator X.endo f.functor g.functor).symm ≪≫
    (Functor.isoWhiskerRight f.comm g.functor ≪≫
      (Functor.associator f.functor Y.endo g.functor ≪≫
        (Functor.isoWhiskerLeft f.functor g.comm ≪≫
          (Functor.associator f.functor g.functor Z.endo).symm)))

/-- The hom-category structure on `PseudoHom X Y`, whose 2-morphisms `f ⟶ g` are natural
transformations `τ : f.functor ⟶ g.functor` intertwining `f.comm` and `g.comm`. -/
instance instCategoryPseudoHom (X Y : CatE.{u}) : Category.{u} (PseudoHom X Y) where
  Hom f g := { τ : f.functor ⟶ g.functor //
    ∀ x : X.cat, f.comm.hom.app x ≫ Y.endo.map (τ.app x) =
      τ.app (X.endo.obj x) ≫ g.comm.hom.app x }
  id f := ⟨𝟙 f.functor, fun x =>
    (congrArg (f.comm.hom.app x ≫ ·) (Y.endo.map_id (f.functor.obj x))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
  comp {f _ _} α β := ⟨α.1 ≫ β.1, fun x =>
    (congrArg (f.comm.hom.app x ≫ ·) (Y.endo.map_comp (α.1.app x) (β.1.app x))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Y.endo.map (β.1.app x)) (α.2 x)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (α.1.app (X.endo.obj x) ≫ ·) (β.2 x)).trans
              (Category.assoc _ _ _).symm))))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Precomposition functor `PseudoHom R B ⥤ PseudoHom X B` induced by `η : PseudoHom X R`. -/
def PseudoHom.precomp {X R : CatE.{u}} (η : PseudoHom X R) (B : CatE.{u}) :
    PseudoHom R B ⥤ PseudoHom X B where
  obj g := η.comp g
  map {g h} α := ⟨Functor.whiskerLeft η.functor α.1, fun x =>
    let eL : (η.comp g).comm.hom.app x =
        g.functor.map (η.comm.hom.app x) ≫ g.comm.hom.app (η.functor.obj x) :=
      (Category.id_comp _).trans
        (congrArg (g.functor.map (η.comm.hom.app x) ≫ ·)
          ((Category.id_comp _).trans (Category.comp_id _)))
    let eR : (η.comp h).comm.hom.app x =
        h.functor.map (η.comm.hom.app x) ≫ h.comm.hom.app (η.functor.obj x) :=
      (Category.id_comp _).trans
        (congrArg (h.functor.map (η.comm.hom.app x) ≫ ·)
          ((Category.id_comp _).trans (Category.comp_id _)))
    let e1 := congrArg (· ≫ B.endo.map (α.1.app (η.functor.obj x))) eL
    let e2 := Category.assoc (g.functor.map (η.comm.hom.app x))
      (g.comm.hom.app (η.functor.obj x)) (B.endo.map (α.1.app (η.functor.obj x)))
    let e3 := congrArg (g.functor.map (η.comm.hom.app x) ≫ ·) (α.2 (η.functor.obj x))
    let e4 := (Category.assoc (g.functor.map (η.comm.hom.app x))
      (α.1.app (R.endo.obj (η.functor.obj x))) (h.comm.hom.app (η.functor.obj x))).symm
    let e5 := congrArg (· ≫ h.comm.hom.app (η.functor.obj x)) (α.1.naturality (η.comm.hom.app x))
    let e6 := Category.assoc (α.1.app (η.functor.obj (X.endo.obj x)))
      (h.functor.map (η.comm.hom.app x)) (h.comm.hom.app (η.functor.obj x))
    let e7 := congrArg (α.1.app (η.functor.obj (X.endo.obj x)) ≫ ·) eR.symm
    e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))⟩
  map_id _ := Subtype.ext (Functor.whiskerLeft_id η.functor)
  map_comp _ _ := Subtype.ext (Functor.whiskerLeft_comp _ _ _)

/-- A full sub-2-category `P` of `Cat_E` is bireflective if every `X : Cat_E` admits `R : Cat_E`
satisfying `P R` and a pseudomorphism `η : PseudoHom X R` such that precomposition with `η` is an
equivalence of hom-categories `PseudoHom R B ⥤ PseudoHom X B` for every `B` satisfying `P B`. -/
def IsBireflective (P : ObjectProperty CatE.{u}) : Prop :=
  ∀ X : CatE.{u}, ∃ (R : CatE.{u}) (_ : P R) (η : PseudoHom X R),
    ∀ B : CatE.{u}, P B → (η.precomp B).IsEquivalence

/-- Predicate for pairs `(C, S)` admitting an endofunctor `F` with `F ⊣ S` and `S ⊣ F`
(Frobenius adjunctions). -/
def isFrobenius : ObjectProperty CatE.{u} := fun X =>
  ∃ F : X.cat ⥤ X.cat, Nonempty (F ⊣ X.endo) ∧ Nonempty (X.endo ⊣ F)

/-- Predicate for pairs `(C, S)` admitting endofunctors `F G` with `F ⊣ S` and `S ⊣ G`
(both a left and a right adjoint). -/
def hasBothAdjoints : ObjectProperty CatE.{u} := fun X =>
  ∃ F G : X.cat ⥤ X.cat, Nonempty (F ⊣ X.endo) ∧ Nonempty (X.endo ⊣ G)

/-- Whether either the Frobenius subcategory or the both-adjoints subcategory is reflective (or
2-categorically bireflective) in `Cat_E`. -/
theorem main :
    Nonempty (Reflective isFrobenius.{u}.ι) ∨
      Nonempty (Reflective hasBothAdjoints.{u}.ι) ∨
      IsBireflective isFrobenius.{u} ∨
      IsBireflective hasBothAdjoints.{u} := by
  sorry

end OMA.S_mo_207014

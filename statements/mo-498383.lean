import Mathlib
/-! # Relationship between Ext functors and adjunctions
https://mathoverflow.net/questions/498383

A precise sufficient condition is given: an additive derived adjunction lifts the
original adjunction, agrees with the original functors on stalk complexes, and
its right adjoint commutes with shifts.
-/
namespace OMA.S_mo_498383
open CategoryTheory
universe u

theorem main : ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    [Abelian C] [Abelian D] [HasExt C] [HasExt D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : D ⥤ C) (G : C ⥤ D) (adj : F ⊣ G)
    (L : DerivedCategory D ⥤ DerivedCategory C)
    (R : DerivedCategory C ⥤ DerivedCategory D) [L.Additive] [R.CommShift ℤ]
    (derivedAdj : L ⊣ R)
    (hL : DerivedCategory.singleFunctor D 0 ⋙ L ≅ F ⋙ DerivedCategory.singleFunctor C 0)
    (hR : DerivedCategory.singleFunctor C 0 ⋙ R ≅ G ⋙ DerivedCategory.singleFunctor D 0)
    (hcompat : ∀ (d : D) (c : C) (f : F.obj d ⟶ c),
      derivedAdj.homEquiv ((DerivedCategory.singleFunctor D 0).obj d)
          ((DerivedCategory.singleFunctor C 0).obj c)
          ((hL.app d).hom ≫ (DerivedCategory.singleFunctor C 0).map f) ≫
        (hR.app c).hom =
      (DerivedCategory.singleFunctor D 0).map ((adj.homEquiv d c) f))
    (d : D) (c : C) (i : ℕ),
    Nonempty (Abelian.Ext (F.obj d) c i ≃+ Abelian.Ext d (G.obj c) i) := by sorry
end OMA.S_mo_498383

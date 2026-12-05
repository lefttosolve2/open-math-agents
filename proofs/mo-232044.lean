import OMAStatements.S_mo_232044

open CategoryTheory

namespace OMA.P_mo_232044

open OMA.S_mo_232044

theorem solution :
    ∀ (R : Type) [Ring R] (C D : CochainComplex (ModuleCat R) ℤ) (f : C ⟶ D),
      (∃ e : HomotopyEquiv C D, e.hom = f) ↔
        Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone f)) 0) := by
  intro R _ C D f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have h1 : (∃ e : HomotopyEquiv C D, e.hom = f) ↔
      IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) := by
    have hinv :=
      HomotopyCategory.inverseImage_quotient_isomorphisms (ModuleCat R) (ComplexShape.up ℤ)
    have hmem : (MorphismProperty.isomorphisms _).inverseImage
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)) f ↔
        HomologicalComplex.homotopyEquivalences (ModuleCat R) (ComplexShape.up ℤ) f := by
      rw [hinv]
    exact hmem.symm
  have h2 : IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) ↔
      Limits.IsZero ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone f)) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).symm
  have h3 : Limits.IsZero ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone f)) ↔
      Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone f)) 0) :=
    HomotopyCategory.isZero_quotient_obj_iff (CochainComplex.mappingCone f)
  exact h1.trans (h2.trans h3)

end OMA.P_mo_232044

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := OMA.P_mo_232044.solution

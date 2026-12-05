import OMAStatements.S_mo_232044
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  have h1 : IsZero ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone f)) ↔
      IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) :=
    Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have h2 := HomotopyCategory.isZero_quotient_obj_iff (CochainComplex.mappingCone f)
  have h3 : (∃ e : HomotopyEquiv C D, e.hom = f) ↔
      IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) := by
    have h4 := HomotopyCategory.inverseImage_quotient_isomorphisms (ModuleCat R)
      (ComplexShape.up ℤ)
    have h5 := congrFun (congrFun (congrFun h4 C) D) f
    exact (iff_of_eq h5).symm
  exact h3.trans (h1.symm.trans h2)

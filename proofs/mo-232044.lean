import OMAStatements.S_mo_232044

open CategoryTheory CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  rw [← HomotopyCategory.isZero_quotient_obj_iff]
  have h := (CochainComplex.mappingCone.triangleh f).isZero₃_iff_isIso₁
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  change (∃ e : HomotopyEquiv C D, e.hom = f) ↔
    Limits.IsZero (CochainComplex.mappingCone.triangleh f).obj₃
  rw [h]
  change (HomologicalComplex.homotopyEquivalences (ModuleCat R) (ComplexShape.up ℤ)) f ↔
    IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f)
  rw [← HomotopyCategory.inverseImage_quotient_isomorphisms]
  rfl

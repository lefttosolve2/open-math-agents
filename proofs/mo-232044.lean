import OMAStatements.S_mo_232044

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have h1 := (CochainComplex.mappingCone.triangleh f).isZero₃_iff_isIso₁ hT
  have h2 := HomotopyCategory.isZero_quotient_obj_iff (CochainComplex.mappingCone f)
  have h3 := HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences f
  exact (h3.symm.trans h1.symm).trans h2

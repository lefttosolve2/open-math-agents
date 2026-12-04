import OMAStatements.S_mo_192108

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  let R := Subring.center A
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R A
  classical
  let b := Pi.basisFun R (Fin n)
  obtain ⟨m,bk⟩ := f.ker.basisOfPid b
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
  haveI : Projective S.X₁ := ModuleCat.projective_of_free bk
  haveI : Projective S.X₂ := ModuleCat.projective_of_free b
  exact (projectiveDimension_le_iff (ModuleCat.of R A) 1).mpr
    (hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance)

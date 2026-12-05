import OMAStatements.S_mo_192108

open OMA.S_mo_192108
open scoped BigOperators

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  classical
  let R := Subring.center A
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R A
  let S := ShortComplex.mk (ModuleCat.ofHom f.ker.subtype) (ModuleCat.ofHom f) (by
    ext x
    exact x.property)
  have mono : Mono S.f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  have epi : Epi S.g := (ModuleCat.epi_iff_surjective _).2 hf
  have hS : S.ShortExact := {
    mono_f := mono
    epi_g := epi
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 (by
      intro x
      exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩) }
  let b := Pi.basisFun R (Fin n)
  have : Projective S.X₁ := ModuleCat.projective_of_free (f.ker.basisOfPid b).2
  have : Projective S.X₂ := ModuleCat.projective_of_free b
  exact (projectiveDimension_le_iff _ 1).2
    (hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance)

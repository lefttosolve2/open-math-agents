import OMAStatements.S_mo_192108

namespace OMA.P_mo_192108

open OMA.S_mo_192108 CategoryTheory

theorem solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  let R := Subring.center A
  -- Pick a finite generating set s of A over R!
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  -- Surjection π : (s → R) →ₗ[R] A
  let F := s → R
  let π : F →ₗ[R] A := Fintype.linearCombination R (fun x : s => x.1)
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    have hrange : LinearMap.range π = Submodule.span R (Set.range (fun x : s => x.1)) :=
      Fintype.range_linearCombination R (fun x : s => x.1)
    rw [hrange]
    have hset : Set.range (fun x : s => x.1) = (s : Set A) := Subtype.range_coe
    rw [hset, hs]
  let K : Submodule R F := LinearMap.ker π
  -- K is a submodule of the finite free R-module F = (s → R) over the PID R, hence K is free!
  obtain ⟨n, bK⟩ := Submodule.basisOfPid (Pi.basisFun R s) K
  have hK_free : Module.Free R K := Module.Free.of_basis bK
  have hF_free : Module.Free R F := inferInstance
  -- Both ModuleCat.of R K and ModuleCat.of R F are projective in ModuleCat R!
  have hK_proj : Projective (ModuleCat.of R K) :=
    ModuleCat.projective_of_free bK
  have hF_proj : Projective (ModuleCat.of R F) :=
    ModuleCat.projective_of_free (Pi.basisFun R s)
  -- Build the short exact sequence 0 → K → F → A → 0 in ModuleCat R!
  let S : ShortComplex (ModuleCat R) :=
    { X₁ := ModuleCat.of R K
      X₂ := ModuleCat.of R F
      X₃ := ModuleCat.of R A
      f := ModuleCat.ofHom K.subtype
      g := ModuleCat.ofHom π
      zero := by
        ext ⟨x, hx⟩
        exact hx }
  have hS_exact : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr fun x =>
        ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy⟩
      mono_f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hπ_surj }
  let _ : Projective S.X₁ := hK_proj
  let _ : Projective S.X₂ := hF_proj
  have hlt2 : HasProjectiveDimensionLT (ModuleCat.of R A) 2 :=
    hS_exact.hasProjectiveDimensionLT_X₃ (n := 1) inferInstance inferInstance
  have hle1 : HasProjectiveDimensionLE (ModuleCat.of R A) 1 := hlt2
  exact (projectiveDimension_le_iff (ModuleCat.of R A) 1).mpr hle1

end OMA.P_mo_192108

theorem OMA.solution : type_of% @OMA.S_mo_192108.main :=
  OMA.P_mo_192108.solution

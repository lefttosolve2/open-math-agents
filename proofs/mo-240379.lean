import OMAStatements.S_mo_240379

namespace OMA.P_mo_240379

open OMA.S_mo_240379 CategoryTheory

universe u

theorem solution : type_of% @OMA.S_mo_240379.main.{u} := by
  intro R _ I J hIJ n
  let fLin : J.map (Ideal.Quotient.mk I) →ₗ[R] (R ⧸ I) :=
    (J.map (Ideal.Quotient.mk I)).restrictScalars R |>.subtype
  let gRing : R ⧸ I →+* R ⧸ J := Ideal.Quotient.factor hIJ
  let gLin : (R ⧸ I) →ₗ[R] (R ⧸ J) :=
    { toFun := gRing
      map_add' := gRing.map_add
      map_smul' := fun r x => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (r * s)) =
          r • Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I s)
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul]
        rfl }
  let f : idealQuotient I J ⟶ ModuleCat.of R (R ⧸ I) := ModuleCat.ofHom fLin
  let g : ModuleCat.of R (R ⧸ I) ⟶ ModuleCat.of R (R ⧸ J) := ModuleCat.ofHom gLin
  have hfg : f ≫ g = 0 := by
    ext x
    rcases x with ⟨y, hy⟩
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨r, hrJ, rfl⟩ := hy
    change gRing (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hrJ
  let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk f g hfg
  have hmono : Mono S.f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact Subtype.ext hab
  have hepi : Epi S.g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.factor_surjective hIJ
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrJ : r ∈ J := by
      have : Ideal.Quotient.mk J r = 0 := by
        simpa [S, g, gLin, gRing, Ideal.Quotient.factor_mk] using hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    exact ⟨⟨Ideal.Quotient.mk I r, Ideal.mem_map_of_mem _ hrJ⟩, rfl⟩
  have hSE : S.ShortExact :=
    { exact := hexact
      mono_f := hmono
      epi_g := hepi }
  refine ⟨?_, ?_, ?_⟩
  · intro hI hJ
    exact hSE.hasProjectiveDimensionLT_X₁ (n + 1) hI hJ
  · intro hI hIJ_dim
    exact hSE.hasProjectiveDimensionLT_X₃ (n + 1) hIJ_dim hI
  · intro hIJ_dim hJ
    exact hSE.hasProjectiveDimensionLT_X₂ (n + 1) hIJ_dim hJ

end OMA.P_mo_240379

theorem OMA.solution : type_of% @OMA.S_mo_240379.main :=
  OMA.P_mo_240379.solution

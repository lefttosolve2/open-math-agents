import OMAStatements.S_mo_192108
import Mathlib

/-!
# Proof of finite projective dimension over a PID center (`mo-192108`)

Let `R = Subring.center A`. Since `A` is finitely generated over `R`, there is a
surjective `R`-linear map `f : (Fin n → R) →ₗ[R] A`. Because `R` is a principal
ideal domain, `K = LinearMap.ker f` is a finitely generated torsion-free submodule
of the free module `Fin n → R`, hence free and projective. Applying
`ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃_iff` to the short exact
sequence `0 → K → Fin n → R → A → 0` yields `HasProjectiveDimensionLT A 2`,
i.e., `projectiveDimension (ModuleCat.of R A) ≤ 1`.
-/

namespace OMA.P_mo_192108

open CategoryTheory

private lemma solve_main :
    ∀ (A : Type*) [Ring A], Subring.center A ≠ ⊤ →
      ∀ [IsDomain (Subring.center A)] [IsPrincipalIdealRing (Subring.center A)]
      [Module.Finite (Subring.center A) A],
      projectiveDimension (ModuleCat.of (Subring.center A) A) ≤ 1 := by
  intro A _ _ _ _ _
  let R := Subring.center A
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R A
  let K : Submodule R (Fin n → R) := LinearMap.ker f
  have _ : Module.Free R K := inferInstance
  have _ : Projective (ModuleCat.of R K) := inferInstance
  have _ : Projective (ModuleCat.of R (Fin n → R)) := inferInstance
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom f) (by ext x; exact x.2)
  have hExact : S.Exact :=
    (ShortComplex.moduleCat_exact_iff S).2 fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hMono : Mono S.f :=
    (ModuleCat.mono_iff_injective S.f).2 Subtype.val_injective
  have hEpi : Epi S.g :=
    (ModuleCat.epi_iff_surjective S.g).2 hf
  have hSE : S.ShortExact :=
    { exact := hExact
      mono_f := hMono
      epi_g := hEpi }
  have hlt1 : HasProjectiveDimensionLT (ModuleCat.of R K) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  have hlt2 : HasProjectiveDimensionLT (ModuleCat.of R A) 2 :=
    (hSE.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).mpr hlt1
  exact (projectiveDimension_le_iff (ModuleCat.of R A) 1).mpr hlt2

end OMA.P_mo_192108

theorem OMA.solution : type_of% @OMA.S_mo_192108.main :=
  OMA.P_mo_192108.solve_main

import OMAStatements.S_mo_39939
import Mathlib

/-!
# Proof for mo-39939: Characterization of affine open complements in `Spec A`

For an affine scheme `X` and an ideal `I` of `Γ(X, ⊤)` with complement open `U = ⨆ f ∈ I, D(f)`:
* `(→)` If `U` is affine, any proper maximal ideal `m` of `Γ(X, U)` containing `Ideal.map res.hom I`
  yields a point `p ∈ PrimeSpectrum Γ(X, U)` whose image `hU.fromSpec.base p` lies in
  `X.basicOpen 1 = U`, hence in `X.basicOpen f` for some `f ∈ I`, forcing `res.hom f ∉ m`,
  contradiction.
* `(←)` If `Ideal.map res.hom I = ⊤`, then its image in `Γ(↑U, ⊤)` via `U.topIso.inv` spans `⊤`,
  and each generator's basic open in `↑U` is the preimage under the open immersion `U.ι` of
  `X.basicOpen f`, which is affine since `X` is affine; `isAffine_of_isAffineOpen_basicOpen`
  concludes `IsAffineOpen U`.
-/

namespace OMA.P_mo_39939
end OMA.P_mo_39939

/-- Complete proof of `OMA.S_mo_39939.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _hX I
  open AlgebraicGeometry CategoryTheory Opposite in
  dsimp only
  set U : X.Opens := ⨆ f : I, X.basicOpen (f : Γ(X, ⊤))
  set res := X.presheaf.map ((homOfLE (show U ≤ ⊤ from le_top)).op)
  constructor
  · intro hU
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let p : PrimeSpectrum Γ(X, U) := ⟨m, hm.isPrime⟩
    have hp1 : p ∈ PrimeSpectrum.basicOpen (1 : Γ(X, U)) := by
      rw [PrimeSpectrum.mem_basicOpen]
      intro h1
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
    have h1 : hU.fromSpec.base p ∈ X.basicOpen (1 : Γ(X, U)) := by
      change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (1 : Γ(X, U))
      rw [hU.fromSpec_preimage_basicOpen]
      exact hp1
    rw [Scheme.basicOpen_one] at h1
    have hmemU : hU.fromSpec.base p ∈ (⨆ f : I, X.basicOpen (f : Γ(X, ⊤))) := h1
    rw [TopologicalSpace.Opens.mem_iSup] at hmemU
    obtain ⟨⟨f, hf⟩, hfx⟩ := hmemU
    have hres_mem : hU.fromSpec.base p ∈ X.basicOpen (res.hom f) := by
      change hU.fromSpec.base p ∈ X.basicOpen (ConcreteCategory.hom res f)
      rw [Scheme.basicOpen_res]
      exact ⟨h1, hfx⟩
    have hp_f : p ∈ PrimeSpectrum.basicOpen (res.hom f) := by
      rw [← hU.fromSpec_preimage_basicOpen]
      exact hres_mem
    rw [PrimeSpectrum.mem_basicOpen] at hp_f
    exact hp_f (hle (Ideal.mem_map_of_mem _ hf))
  · intro hmap
    change IsAffine ↑U
    let φ : Γ(X, U) ⟶ Γ(↑U, ⊤) := U.topIso.inv
    let s : Set Γ(↑U, ⊤) := (φ.hom.comp res.hom) '' (I : Set Γ(X, ⊤))
    refine isAffine_of_isAffineOpen_basicOpen s ?_ ?_
    · have hspan : Ideal.span s = Ideal.map φ.hom (Ideal.map res.hom I) := by
        rw [Ideal.map_map]
        refine le_antisymm ?_ ?_
        · exact Ideal.span_le.mpr (by rintro _ ⟨g, hg, rfl⟩; exact Ideal.mem_map_of_mem _ hg)
        · exact Ideal.map_le_iff_le_comap.mpr (fun g hg => Ideal.subset_span ⟨g, hg, rfl⟩)
      rw [hspan, hmap, Ideal.map_top]
    · rintro _ ⟨f, hf, rfl⟩
      have haff_f : IsAffineOpen (X.basicOpen f) :=
        (isAffineOpen_top X).basicOpen f
      have hle_U : X.basicOpen f ≤ U :=
        le_iSup (fun g : I => X.basicOpen (g : Γ(X, ⊤))) ⟨f, hf⟩
      have hres_eq : X.basicOpen (res.hom f) = X.basicOpen f := by
        change X.basicOpen (ConcreteCategory.hom res f) = X.basicOpen f
        rw [Scheme.basicOpen_res]
        exact inf_eq_right.mpr hle_U
      have haff_res : IsAffineOpen (X.basicOpen (res.hom f)) := hres_eq ▸ haff_f
      have hrange : X.basicOpen (res.hom f) ≤ U.ι.opensRange := by
        rw [hres_eq]
        exact hle_U.trans (by simp [Scheme.Opens.opensRange_ι])
      have haff_pre : IsAffineOpen (U.ι ⁻¹ᵁ X.basicOpen (res.hom f)) :=
        haff_res.preimage_of_isOpenImmersion U.ι hrange
      have hbo_eq : (U : Scheme).basicOpen (φ.hom (res.hom f)) = U.ι ⁻¹ᵁ X.basicOpen (res.hom f) := by
        rw [Scheme.Hom.preimage_basicOpen]
        have hmor : φ ≫ (U : Scheme).presheaf.map (eqToHom U.ι_preimage_self).op = U.ι.app U := by
          simp [φ, Scheme.Opens.topIso_inv, Scheme.Opens.ι_app]
          erw [← X.presheaf.map_comp]
          exact congrArg X.presheaf.map (Subsingleton.elim _ _)
        have happ : (U.ι.app U).hom (res.hom f) =
            ((U : Scheme).presheaf.map (eqToHom U.ι_preimage_self).op).hom (φ.hom (res.hom f)) := by
          rw [← hmor]
          rfl
        rw [happ, Scheme.basicOpen_res]
        simp [U.ι_preimage_self]
      exact hbo_eq ▸ haff_pre

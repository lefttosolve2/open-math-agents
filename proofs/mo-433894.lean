import OMAStatements.S_mo_433894
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_433894.main := by
  refine ⟨Spec (CommRingCat.of ℂ), Spec (CommRingCat.of ℝ),
    Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)), ?_, ?_⟩
  · have hff : (CommRingCat.ofHom (algebraMap ℝ ℂ)).hom.FaithfullyFlat :=
      RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
    obtain ⟨h1, h2⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
    exact Flat.epi_of_flat_of_surjective _
  · intro H
    obtain ⟨U, j, u, s, hU, hj, hju, hs⟩ :=
      H (Spec (CommRingCat.of ℝ)) inferInstance (𝟙 _) default
    have : Epi j.base :=
      ConcreteCategory.epi_of_surjective _ (fun y => ⟨u, Subsingleton.elim _ _⟩)
    have : IsIso j := IsOpenImmersion.isIso j
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (inv j ≫ s)
    have hI : (ψ.hom Complex.I) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    nlinarith [sq_nonneg (ψ.hom Complex.I)]

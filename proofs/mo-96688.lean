import OMAStatements.S_mo_96688
import Mathlib
open OMA.S_mo_96688
private theorem localCrit (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] : bad R N ↔ ¬ Module.Free R N := by
  classical
  constructor
  · rintro ⟨n,f,hf,h⟩ hfree
    apply h
    apply (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mp
    have lift : ∃ g : N →ₗ[R] (Fin n → R), f.comp g = LinearMap.id := by
      exact Module.projective_lifting_property f LinearMap.id hf
    obtain ⟨g,hg⟩ := lift
    let t := LinearMap.id - g.comp f
    refine ⟨t.codRestrict _ (fun x => ?_), ?_⟩
    · have hx := DFunLike.congr_fun hg (f x)
      simpa [t, LinearMap.mem_ker] using sub_eq_zero.mpr hx.symm
    · ext x
      simp [t, x.property] 
  · intro h
    obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R N
    refine ⟨n,f,hf,?_⟩
    intro hinj
    have hs := (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr hinj
    obtain ⟨r,hr⟩ := hs
    have split : ∃ g : N →ₗ[R] (Fin n → R), f.comp g = LinearMap.id := by
      let t := LinearMap.id - f.ker.subtype.comp r
      have ht : f.ker ≤ t.ker := by
        intro x hx
        have hy := DFunLike.congr_fun hr (⟨x,hx⟩ : f.ker)
        exact sub_eq_zero.mpr (congrArg Subtype.val hy).symm
      let e := f.quotKerEquivOfSurjective hf
      refine ⟨(f.ker.liftQ t ht).comp e.symm.toLinearMap, ?_⟩
      ext y
      obtain ⟨x,rfl⟩ := hf y
      change f ((f.ker.liftQ t ht) (e.symm (f x))) = f x
      have he : e.symm (f x) = f.ker.mkQ x := e.symm_apply_eq.mpr rfl
      rw [he]
      change f (x - (r x : Fin n → R)) = f x
      simp [(r x).property]
    obtain ⟨g,hg⟩ := split
    letI : Module.Projective R N := Module.Projective.of_split g f hg
    apply h
    first | exact Module.free_of_flat_of_isLocalRing | exact Module.free_of_flat_of_isLocalRing R N | exact IsLocalRing.free_of_flat R N | exact IsLocalRing.free_of_flat | solve_by_elim [IsLocalRing.free_of_flat_of_finite] | exact Module.free_of_flat_of_isLocalRing (R := R) (M := N) | exact Module.free_of_finite_flat | exact Module.free_of_flat | exact IsLocalRing.free_of_finite_of_flat | exact Module.free_of_flat_of_isLocalRing _ _ | exact IsLocalRing.free_of_projective | exact IsLocalRing.free_of_flat_of_finite | exact IsLocalRing.free_of_flat_of_finitePresentation | exact Module.Flat.free_of_localRing | exact Module.free_of_flat_of_localRing | exact Module.free_of_projective_of_isLocalRing | exact Module.free_of_flat_of_local

theorem OMA.solution : type_of% @OMA.S_mo_96688.main := by
  intro A _ _ M _ _ _
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp (Module.isOpen_freeLocus (R := A) (M := M)).isClosed_compl
  refine ⟨Ideal.span s, ?_⟩
  intro p hp
  rw [Ideal.span_le, localCrit]
  change (⟨p, inferInstance⟩ : PrimeSpectrum A) ∈ (Module.freeLocus A M)ᶜ ↔ _
  rw [hs]
  rfl

import OMAStatements.S_mo_468572
import Mathlib

open WeakDual in
theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨CharacterSpace.equivAlgHom f, hf⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨CharacterSpace.equivAlgHom.symm φ, hφ⟩
  · constructor
    · intro hI
      have hker : RingHom.ker I.toCharacterSpace = I := by
        have hle : I ≤ RingHom.ker I.toCharacterSpace := fun a ha =>
          (RingHom.mem_ker).mpr (Ideal.toCharacterSpace_apply_eq_zero_of_mem I ha)
        have hne : RingHom.ker I.toCharacterSpace ≠ ⊤ := by
          intro h
          have h1 : (1 : A) ∈ RingHom.ker I.toCharacterSpace := h ▸ Submodule.mem_top
          rw [RingHom.mem_ker, map_one] at h1
          exact one_ne_zero h1
        exact (hI.eq_of_le hne hle).symm
      refine ⟨I.toCharacterSpace, hker, fun ψ hψ => ?_⟩
      ext a
      have hmem : a - algebraMap ℂ A (I.toCharacterSpace a) ∈ RingHom.ker ψ := by
        have hψ' : RingHom.ker ψ = RingHom.ker I.toCharacterSpace := hψ.trans hker.symm
        rw [hψ', RingHom.mem_ker, map_sub, AlgHomClass.commutes]
        simp
      rw [RingHom.mem_ker, map_sub, AlgHomClass.commutes] at hmem
      simpa [sub_eq_zero] using hmem
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      exact RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨algebraMap ℂ A z, (AlgHomClass.commutes φ z).trans rfl⟩)

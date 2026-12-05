import OMAStatements.S_mo_468572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨WeakDual.CharacterSpace.equivAlgHom f, by simpa using hf⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨WeakDual.CharacterSpace.equivAlgHom.symm φ, by simpa using hφ⟩
  · constructor
    · intro hI
      haveI := hI
      have hle : I ≤ RingHom.ker (I.toCharacterSpace) := fun a ha =>
        (RingHom.mem_ker).mpr (Ideal.toCharacterSpace_apply_eq_zero_of_mem I ha)
      have hmax : (RingHom.ker (I.toCharacterSpace)).IsMaximal := inferInstance
      have heq : RingHom.ker (I.toCharacterSpace) = I :=
        (hI.eq_of_le hmax.ne_top hle).symm
      exact ⟨I.toCharacterSpace, heq,
        fun ψ hψ => WeakDual.CharacterSpace.ext_ker (hψ.trans heq.symm)⟩
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      infer_instance

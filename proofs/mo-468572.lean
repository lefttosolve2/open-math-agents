import OMAStatements.S_mo_468572
import Mathlib

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  constructor
  · intro x z
    rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨WeakDual.CharacterSpace.equivAlgHom f, ?_⟩
      rw [WeakDual.CharacterSpace.equivAlgHom_coe]
      exact hf
    · rintro ⟨φ, hφ⟩
      refine ⟨WeakDual.CharacterSpace.equivAlgHom.symm φ, ?_⟩
      rw [WeakDual.CharacterSpace.equivAlgHom_symm_coe]
      exact hφ
  · intro I
    constructor
    · intro hI
      have hle : I ≤ RingHom.ker I.toCharacterSpace := fun a ha =>
        RingHom.mem_ker.2 (I.toCharacterSpace_apply_eq_zero_of_mem ha)
      have hsurj : Function.Surjective I.toCharacterSpace := fun z =>
        ⟨algebraMap ℂ A z, AlgHomClass.commutes _ z⟩
      have hmax := RingHom.ker_isMaximal_of_surjective I.toCharacterSpace hsurj
      have heq : RingHom.ker I.toCharacterSpace = I := (hI.eq_of_le hmax.ne_top hle).symm
      exact ⟨I.toCharacterSpace, heq, fun ψ hψ =>
        WeakDual.CharacterSpace.ext_ker (hψ.trans heq.symm)⟩
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      exact RingHom.ker_isMaximal_of_surjective φ fun z =>
        ⟨algebraMap ℂ A z, AlgHomClass.commutes _ z⟩

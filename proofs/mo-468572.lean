import OMAStatements.S_mo_468572
open OMA.S_mo_468572
open WeakDual
namespace OMAAux_S_mo_468572
open WeakDual
theorem main_aux :
    ∀ (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    (∀ x : A, ∀ z : ℂ, z ∈ spectrum ℂ x ↔ ∃ φ : A →ₐ[ℂ] ℂ, φ x = z) ∧
    (∀ I : Ideal A, I.IsMaximal ↔ ∃! φ : characterSpace ℂ A, RingHom.ker φ = I)  := by
  intro A _ _ _
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨CharacterSpace.toAlgHom f, hf⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨CharacterSpace.equivAlgHom.symm φ, hφ⟩
  · constructor
    · intro hI
      have h1 : I ≤ RingHom.ker I.toCharacterSpace := fun a ha =>
        RingHom.mem_ker.mpr (I.toCharacterSpace_apply_eq_zero_of_mem ha)
      have h2 : I = RingHom.ker I.toCharacterSpace :=
        hI.eq_of_le (WeakDual.ker_isMaximal _).ne_top h1
      refine ⟨I.toCharacterSpace, h2.symm, fun ψ hψ => ?_⟩
      exact CharacterSpace.ext_ker (hψ.trans h2)
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      exact WeakDual.ker_isMaximal φ
end OMAAux_S_mo_468572

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by exact @OMAAux_S_mo_468572.main_aux

import OMAStatements.S_mo_468572
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  constructor
  · intro x z
    rw [CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨φ, hφ⟩
      exact ⟨CharacterSpace.equivAlgHom φ, hφ⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨CharacterSpace.equivAlgHom.symm φ, hφ⟩
  · intro I
    constructor
    · intro hI
      let : I.IsMaximal := hI
      let φ := I.toCharacterSpace
      have hφ : RingHom.ker φ = I := by
        have hsub : I ≤ RingHom.ker φ :=
          fun _ h ↦ RingHom.mem_ker.2 (I.toCharacterSpace_apply_eq_zero_of_mem h)
        have hmax : (RingHom.ker φ).IsMaximal := inferInstance
        exact (hI.eq_of_le hmax.ne_top hsub).symm
      refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
      ext x
      have he : x - algebraMap ℂ A (φ x) ∈ RingHom.ker φ := by
        apply RingHom.mem_ker.2
        simp [AlgHomClass.commutes]
      rw [hφ, ← hψ] at he
      have hh := RingHom.mem_ker.1 he
      simpa [AlgHomClass.commutes, sub_eq_zero] using hh
    · rintro ⟨φ, rfl, _⟩
      infer_instance

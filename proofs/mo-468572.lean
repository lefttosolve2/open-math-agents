import OMAStatements.S_mo_468572

open OMA.S_mo_468572

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  constructor
  · intro x z
    rw [CharacterSpace.mem_spectrum_iff_exists]
    exact ⟨fun ⟨φ, hφ⟩ => ⟨CharacterSpace.equivAlgHom φ, hφ⟩,
      fun ⟨φ, hφ⟩ => ⟨CharacterSpace.equivAlgHom.symm φ, hφ⟩⟩
  · intro I
    constructor
    · intro hI
      letI : I.IsMaximal := hI
      have hk : RingHom.ker I.toCharacterSpace = I :=
        hI.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) (fun x hx =>
          RingHom.mem_ker.mpr (I.toCharacterSpace_apply_eq_zero_of_mem hx))
        |>.symm
      exact ⟨I.toCharacterSpace, hk, fun ψ hψ => CharacterSpace.ext_ker (hψ.trans hk.symm)⟩
    · rintro ⟨φ, rfl, _⟩
      infer_instance

import OMAStatements.S_mo_342268

theorem OMA.solution : type_of% @OMA.S_mo_342268.main := by
  intro N _ χ
  let L := AlgebraicClosure ℚ
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L N
  refine ⟨χ.comp (hζ.autToPow ℚ), ?_, ?_⟩
  · intro η hη σ a hEq
    change χ (hζ.autToPow ℚ σ) = χ a
    congr 1
    have hchange : hζ.autToPow ℚ σ = hη.autToPow ℚ σ :=
      (hζ.autToPow_eq_modularCyclotomicCharacter N ℚ σ).trans
        (hη.autToPow_eq_modularCyclotomicCharacter N ℚ σ).symm
    rw [hchange]
    apply Units.ext
    apply ZMod.val_injective
    apply hη.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hη.autToPow_spec ℚ σ, hEq]
  · intro ρ hρ
    apply MonoidHom.ext
    intro σ
    exact hρ ζ hζ σ _ (hζ.autToPow_spec ℚ σ).symm

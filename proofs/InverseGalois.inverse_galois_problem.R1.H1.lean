import OMAReductions.R_InverseGalois_inverse_galois_problem_R1

-- Step InverseGalois.inverse_galois_problem.R1.H1: Cayley embedding bridge.

open InverseGalois

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1.H1 := by
  intro h G _ _
  by_cases hG : Nontrivial G
  · let e := Fintype.equivFin G
    let φ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
      e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
    have hφ : Function.Injective φ :=
      (e.permCongrHom.comp_injective _).mpr MulAction.toPerm_injective
    have hn : 2 ≤ Fintype.card G := Fintype.one_lt_card_iff_nontrivial.mpr hG
    have hH : Nontrivial φ.range := (MonoidHom.ofInjective hφ).symm.toEquiv.nontrivial
    obtain ⟨f, hf, ⟨i⟩⟩ := h _ φ.range hn hH
    have : IsGalois ℚ f.SplittingField :=
      @IsGalois.of_separable_splitting_field ℚ _ f.SplittingField _ _ f
        (Polynomial.IsSplittingField.splittingField f) hf
    exact ⟨⟨{ L := f.SplittingField
              to_field := inferInstance
              to_algebra := inferInstance
              to_isGalois := inferInstance
              iso := (MonoidHom.ofInjective hφ).trans i }⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hG
    haveI : Unique G := uniqueOfSubsingleton 1
    haveI : Unique (ℚ ≃ₐ[ℚ] ℚ) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨⟨{ L := ℚ
              to_field := inferInstance
              to_algebra := inferInstance
              to_isGalois := inferInstance
              iso := MulEquiv.ofUnique }⟩⟩

import OMAStatements.S_mo_240379

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] R ⧸ I :=
    (Submodule.subtype (J.map (Ideal.Quotient.mk I))).restrictScalars R
  let g : R ⧸ I →ₗ[R] R ⧸ J := Submodule.factor hIJ
  have hg : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := fun r => rfl
  let S : ShortComplex (ModuleCat.{_} R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext ⟨x, hx⟩
      obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
      show g (Ideal.Quotient.mk I j) = 0
      rw [hg, Ideal.Quotient.eq_zero_iff_mem]
      exact hj)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hy' : g (Ideal.Quotient.mk I r) = 0 := hy
      rw [hg, Ideal.Quotient.eq_zero_iff_mem] at hy'
      exact ⟨⟨Ideal.Quotient.mk I r, Ideal.mem_map_of_mem _ hy'⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]
      exact Subtype.val_injective
    · rw [ModuleCat.epi_iff_surjective]
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk I r, rfl⟩
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact hS.hasProjectiveDimensionLT_X₁ (n+1) h1 h2
  · exact hS.hasProjectiveDimensionLT_X₃ (n+1) h2 h1
  · exact hS.hasProjectiveDimensionLT_X₂ (n+1) h1 h2

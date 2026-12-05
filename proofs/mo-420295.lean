import OMAStatements.S_mo_420295

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  constructor
  · constructor
    · intro h
      obtain ⟨e, he⟩ :=
        Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) (add_zero 1) h
      refine ⟨Ext.addEquiv₀ e, Ext.addEquiv₀.symm.injective ?_⟩
      simpa only [Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
        Ext.mk₀_addEquiv₀_apply] using he
    · rintro ⟨ψ, rfl⟩
      rw [← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · intro ψ₀ h₀ ψ hψ
    have hd : s.f ≫ (ψ - ψ₀) = 0 := by simp [Preadditive.comp_sub, h₀, hψ]
    obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₂ hs k (Ext.mk₀ (ψ - ψ₀)) (by
      simp [Ext.mk₀_comp_mk₀, hd])
    let θ := Ext.addEquiv₀ e
    have hθ : s.g ≫ θ = ψ - ψ₀ := by
      apply Ext.addEquiv₀.symm.injective
      simpa only [θ, Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply] using he
    refine ⟨θ, by dsimp only; rw [hθ]; abel, ?_⟩
    intro θ' hθ'
    haveI : Epi s.g := hs.epi_g
    change ψ = ψ₀ + s.g ≫ θ' at hθ'
    apply (cancel_epi s.g).1
    rw [hθ]
    exact (eq_sub_iff_add_eq).2 (by rw [add_comm, ← hθ'])

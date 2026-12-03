import OMAStatements.S_mo_420295

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨ξ, hξ⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) rfl h
    refine ⟨Ext.homEquiv₀ ξ, Ext.homEquiv₀.symm.injective ?_⟩
    change Ext.mk₀ (s.f ≫ Ext.homEquiv₀ ξ) = Ext.mk₀ φ
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hξ
  · rintro ⟨ψ, hψ⟩
    rw [← hψ, ← Ext.mk₀_comp_mk₀]
    exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · intro ψ₀ h₀ ψ hψ
    have hh : s.f ≫ (ψ - ψ₀) = 0 := by rw [Preadditive.comp_sub, hψ, h₀, sub_self]
    let c := CokernelCofork.ofπ (ψ - ψ₀) hh
    let θ : s.X₃ ⟶ k := hs.gIsCokernel.desc c
    have hθ : s.g ≫ θ = ψ - ψ₀ := Cofork.IsColimit.π_desc hs.gIsCokernel
    refine ⟨θ, ?_, ?_⟩
    · change ψ = ψ₀ + (s.g ≫ θ)
      rw [hθ]
      abel
    · intro η hη
      change ψ = ψ₀ + (s.g ≫ η) at hη
      let _ : Epi s.g := hs.epi_g
      apply (cancel_epi s.g).mp
      rw [hθ, hη]
      abel

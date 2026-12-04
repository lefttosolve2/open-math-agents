import OMAStatements.S_mo_420295
import Mathlib

-- Credit: @Oceanswave

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  constructor
  · constructor
    · intro h
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ)
        (show 1 + 0 = 1 by decide) h
      have hmk : Ext.mk₀ (s.f ≫ Ext.homEquiv₀ x₂) = Ext.mk₀ φ := by
        rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hx₂]
      exact ⟨Ext.homEquiv₀ x₂, (Ext.mk₀_bijective s.X₁ k).1 hmk⟩
    · rintro ⟨ψ, hψ⟩
      rw [← hψ, ← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · intro ψ₀ hψ₀ ψ hψ
    have := hs.epi_g
    have hdiff : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, hψ, hψ₀, sub_self]
    refine ⟨hs.exact.desc (ψ - ψ₀) hdiff, ?_, ?_⟩
    · dsimp only
      rw [hs.exact.g_desc]
      abel
    · intro θ hθ
      apply (cancel_epi s.g).mp
      rw [hs.exact.g_desc, hθ]
      abel

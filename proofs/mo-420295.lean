import OMAStatements.S_mo_420295
import Mathlib

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  have hepi := hs.epi_g
  refine ⟨⟨fun h => ?_, fun ⟨ψ, hψ⟩ => ?_⟩, fun ψ₀ h₀ ψ h1 => ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k _ _ h
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx₂
    exact ⟨ψ, (Ext.mk₀_bijective s.X₁ k).1 hx₂⟩
  · subst hψ
    rw [← Ext.mk₀_comp_mk₀]
    exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · have hk : s.f ≫ (ψ - ψ₀) = 0 := by rw [Preadditive.comp_sub, h1, h₀, sub_self]
    refine ⟨hs.exact.desc (ψ - ψ₀) hk, ?_, fun θ hθ => ?_⟩
    · simp
    · rw [← cancel_epi s.g, ShortComplex.Exact.g_desc, eq_sub_iff_add_eq']
      exact hθ.symm

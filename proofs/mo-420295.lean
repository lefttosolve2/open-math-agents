import OMAStatements.S_mo_420295
import Mathlib

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  refine ⟨⟨fun h => ?_, fun ⟨ψ, hψ⟩ => ?_⟩, fun ψ₀ hψ₀ ψ hψ => ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) _ h
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    refine ⟨ψ, (Ext.mk₀_bijective _ _).1 ?_⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact hx₂
  · subst hψ
    rw [← Ext.mk₀_comp_mk₀]
    exact hs.extClass_comp_assoc _
  · have hz : s.f ≫ (ψ - ψ₀) = 0 := by rw [Preadditive.comp_sub, hψ, hψ₀, sub_self]
    have := hs.epi_g
    refine ⟨hs.exact.desc (ψ - ψ₀) hz, ?_, ?_⟩
    · show ψ = ψ₀ + s.g ≫ hs.exact.desc (ψ - ψ₀) hz
      rw [hs.exact.g_desc]
      abel
    · intro θ hθ
      rw [← cancel_epi s.g, hs.exact.g_desc, hθ]
      abel

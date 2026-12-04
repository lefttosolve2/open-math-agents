import OMAStatements.S_mo_420295
import Mathlib

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  constructor
  · constructor
    · intro h
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) (show 1 + 0 = 1 by decide) h
      have bij (X Y : ModuleCat R) : Function.Bijective (Ext.mk₀ : (X ⟶ Y) → Abelian.Ext X Y 0) := by
        first | exact Ext.bijective_mk₀ | exact Ext.bijective_mk₀ X Y | exact Ext.addEquiv₀.symm.bijective | exact (Ext.addEquiv₀ X Y).symm.bijective | exact Ext.addEquiv₀.bijective | exact (Ext.addEquiv₀ X Y).bijective | exact (Ext.homEquiv₀ X Y).bijective | solve_by_elim
      obtain ⟨ψ, rfl⟩ := (bij _ _).surjective x
      exact ⟨ψ, (bij _ _).injective (by simpa using hx)⟩
    · rintro ⟨ψ, rfl⟩
      simp [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc, hs.extClass_comp]
  · intro ψ₀ h₀ ψ hψ
    have hz : s.f ≫ (ψ - ψ₀) = 0 := by simp [Preadditive.comp_sub, h₀, hψ]
    let θ : s.X₃ ⟶ k := hs.gIsCokernel.desc (CokernelCofork.ofπ (ψ - ψ₀) hz)
    have hθ : s.g ≫ θ = ψ - ψ₀ := hs.gIsCokernel.fac _ WalkingParallelPair.one
    refine ⟨θ, by change ψ = ψ₀ + s.g ≫ θ; rw [hθ]; abel, ?_⟩
    intro y hy
    letI := hs.epi_g
    apply (cancel_epi s.g).mp
    rw [hθ, hy]
    abel

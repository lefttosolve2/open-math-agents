import OMAStatements.S_mo_169152
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_169152 in
theorem OMA.r83w7_mo169152 :
    ∀ (X A B C : Type)
      [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
      [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
      (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
      (γ : X →⋆ₙₐ[ℂ] A) (δ : X →⋆ₙₐ[ℂ] B)
      (hpb : IsCStarPullback α β γ δ),
      (∃! χ : pullbackSubalgebra α β →⋆ₙₐ[ℂ] X,
        γ.comp χ = pullbackFst α β ∧
        δ.comp χ = pullbackSnd α β ∧
        χ.comp (comparisonMap α β γ δ hpb.1) = NonUnitalStarAlgHom.id ℂ X ∧
        (comparisonMap α β γ δ hpb.1).comp χ =
          NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β)) ∧
      (∀ x : X, γ x = 0 → δ x = 0 → x = 0) ∧
      (∀ a : A, (∃ x : X, γ x = a) ↔ (∃ b : B, α a = β b)) ∧
      (∀ b : B, (∃ x : X, δ x = b) ↔ (∃ a : A, α a = β b)) ∧
      (∀ b : B, β b = 0 ↔ ∃ x : X, γ x = 0 ∧ δ x = b) ∧
      (∀ a : A, α a = 0 ↔ ∃ x : X, δ x = 0 ∧ γ x = a) := by
  intro X A B C _ _ _ _ α β γ δ hpb
  have hcomm : α.comp (pullbackFst α β) = β.comp (pullbackSnd α β) := by
    ext p
    exact p.2
  obtain ⟨χ, ⟨hχ1, hχ2⟩, hχu⟩ := hpb.2 (pullbackSubalgebra α β) _ _ hcomm
  have hg : ∀ p, γ (χ p) = (p : A × B).1 := fun p => DFunLike.congr_fun hχ1 p
  have hd : ∀ p, δ (χ p) = (p : A × B).2 := fun p => DFunLike.congr_fun hχ2 p
  have hc : ∀ x, α (γ x) = β (δ x) := fun x => DFunLike.congr_fun hpb.1 x
  have hXu : ∀ h₁ h₂ : X →⋆ₙₐ[ℂ] X, γ.comp h₁ = γ → δ.comp h₁ = δ →
      γ.comp h₂ = γ → δ.comp h₂ = δ → h₁ = h₂ := by
    intro h₁ h₂ a b c d
    obtain ⟨_, _, hu⟩ := hpb.2 X γ δ hpb.1
    exact (hu h₁ ⟨a, b⟩).trans (hu h₂ ⟨c, d⟩).symm
  have hcs : χ.comp (comparisonMap α β γ δ hpb.1) = NonUnitalStarAlgHom.id ℂ X := by
    apply hXu
    · ext x; exact hg _
    · ext x; exact hd _
    · rfl
    · rfl
  have hsc : (comparisonMap α β γ δ hpb.1).comp χ =
      NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β) := by
    ext p
    · exact hg p
    · exact hd p
  have hinv : ∀ x, χ (comparisonMap α β γ δ hpb.1 x) = x := fun x => DFunLike.congr_fun hcs x
  refine ⟨⟨χ, ⟨hχ1, hχ2, hcs, hsc⟩, fun χ' h => hχu χ' ⟨h.1, h.2.1⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h1 h2
    rw [← hinv x]
    have : comparisonMap α β γ δ hpb.1 x = 0 := by
      apply Subtype.ext
      exact Prod.ext h1 h2
    rw [this, map_zero]
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, hc x⟩
    · rintro ⟨b, hb⟩
      exact ⟨χ ⟨(a, b), hb⟩, hg _⟩
  · intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, hc x⟩
    · rintro ⟨a, ha⟩
      exact ⟨χ ⟨(a, b), ha⟩, hd _⟩
  · intro b
    constructor
    · intro hb
      have hm : α 0 = β b := by rw [map_zero, hb]
      exact ⟨χ ⟨(0, b), hm⟩, hg _, hd _⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hc, hx, map_zero]
  · intro a
    constructor
    · intro ha
      have hm : α a = β 0 := by rw [map_zero, ha]
      exact ⟨χ ⟨(a, 0), hm⟩, hd _, hg _⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hc, hx, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := OMA.r83w7_mo169152

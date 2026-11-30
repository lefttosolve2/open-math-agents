import OMAStatements.S_arxiv_1903_07042
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ D hS hA x dx w u y
  simp only
  have hS1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hS2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hA1 : A₂₂⁻¹ * A₂₂ = 1 := Matrix.nonsing_inv_mul A₂₂ hA
  have hA2 : A₂₂ * A₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂₂ hA
  have kS1 : ∀ v, S⁻¹ *ᵥ (S *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hS1, one_mulVec]
  have kS2 : ∀ v, S *ᵥ (S⁻¹ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hS2, one_mulVec]
  have kA1 : ∀ v, A₂₂⁻¹ *ᵥ (A₂₂ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hA1, one_mulVec]
  have kA2 : ∀ v, A₂₂ *ᵥ (A₂₂⁻¹ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hA2, one_mulVec]
  simp only [sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hw : w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by
      have : A₂₂ *ᵥ w = -(A₂₁ *ᵥ x + B₂ *ᵥ u) := by
        rw [eq_neg_iff_add_eq_zero]; rw [h2]; abel
      rw [← kA1 w, this, mulVec_neg]
    subst hw
    refine ⟨?_, rfl, ?_⟩
    · rw [← kS1 dx, h1]
      simp only [mulVec_add, mulVec_neg]
      abel
    · rw [h3]
      simp only [mulVec_add, mulVec_neg]
      abel
  · rintro ⟨h1, h2, h3⟩
    subst h2 h1 h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [mulVec_add, mulVec_neg, kS2, mulVec_sub]
      abel
    · simp only [mulVec_add, mulVec_neg, kA2]
      abel
    · simp only [mulVec_add, mulVec_neg]
      abel

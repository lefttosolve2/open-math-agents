import OMAStatements.S_arxiv_1903_07042
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ D hS hA x dx w u y
  simp only []
  have hSS : ∀ v, S *ᵥ (S⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  have hSS' : ∀ v, S⁻¹ *ᵥ (S *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec]
  have hAA : ∀ v, A₂₂ *ᵥ (A₂₂⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hAA' : ∀ v, A₂₂⁻¹ *ᵥ (A₂₂ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hw : w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by
      have e : A₂₂ *ᵥ w = -(A₂₁ *ᵥ x + B₂ *ᵥ u) := by
        rw [eq_neg_iff_add_eq_zero, h2]; abel
      rw [← hAA' w, e, mulVec_neg]
    subst hw
    refine ⟨?_, rfl, ?_⟩
    · rw [← hSS' dx, h1]
      simp only [mulVec_add, mulVec_neg, sub_mulVec, mulVec_sub, ← mulVec_mulVec, Matrix.mul_assoc]
      abel
    · rw [h3]
      simp only [mulVec_add, mulVec_neg, sub_mulVec, mulVec_sub, ← mulVec_mulVec, Matrix.mul_assoc]
      abel
  · rintro ⟨h1, h2, h3⟩
    subst h2
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      simp only [mulVec_add, mulVec_neg, sub_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, hSS, mulVec_sub]
      abel
    · simp only [mulVec_add, mulVec_neg, hAA]
      abel
    · rw [h3]
      simp only [mulVec_add, mulVec_neg, sub_mulVec, mulVec_sub, ← mulVec_mulVec, Matrix.mul_assoc]
      abel

import OMAStatements.S_arxiv_2103_10117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_10117.main := by
  intro R _ e₁ e₂ v₁₂ v₂₁ w₁₂ w₂₁ g₁ g₂ g₂inv h1 h2 h3 h4 h5 h6 h7 h8
  have k1 : w₁₂ * g₂ * w₂₁ = e₁ - g₁ := by rw [h8]; abel
  have k2 : w₁₂ * g₂ * w₂₁ = v₁₂ * w₂₁ := by
    rw [h6, h7, show v₁₂ * g₂inv * g₂ * (g₂inv * v₂₁) = v₁₂ * (g₂inv * g₂) * (g₂inv * v₂₁) by
      noncomm_ring, h3, h1]
  have k3 : w₁₂ * g₂ * w₂₁ = w₁₂ * v₂₁ := by
    rw [k2, h6, h7]; noncomm_ring
  have k4 : v₂₁ * v₁₂ = g₂ - e₂ := by rw [h5]; abel
  have k5 : g₂ * w₂₁ * v₁₂ = v₂₁ * v₁₂ := by
    rw [h7, show g₂ * (g₂inv * v₂₁) * v₁₂ = (g₂ * g₂inv) * v₂₁ * v₁₂ by noncomm_ring, h4, h2]
  have k6 : v₂₁ * w₁₂ * g₂ = v₂₁ * v₁₂ := by
    rw [h6, show v₂₁ * (v₁₂ * g₂inv) * g₂ = v₂₁ * (v₁₂ * (g₂inv * g₂)) by noncomm_ring, h3, h1]
  refine ⟨k1, ?_, ?_, k4, ?_, ?_⟩
  · rw [← k2, k1]
  · rw [← k3, k1]
  · rw [k5, k4]
  · rw [k6, k4]

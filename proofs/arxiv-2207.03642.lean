import OMAStatements.S_arxiv_2207_03642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσc, hσm⟩ := hσ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hτc, hτm⟩
    refine ⟨hτc.mul hσc, ?_⟩
    intro g h
    have h1 : τ (g * h) = τ g * (σ g * (action g) (τ h) * (σ g)⁻¹) := hτm g h
    have h2 : σ (g * h) = σ g * (action g) (σ h) := hσm g h
    show τ (g * h) * σ (g * h) = τ g * σ g * (action g) (τ h * σ h)
    rw [h1, h2, map_mul]
    simp [mul_assoc]
  · rintro ⟨hc, hm⟩
    have hτc : Continuous τ := by
      have hc' : Continuous (fun g => (τ g * σ g) * (σ g)⁻¹) := hc.mul hσc.inv
      have he : (fun g => (τ g * σ g) * (σ g)⁻¹) = τ := by
        funext g
        exact mul_inv_cancel_right (τ g) (σ g)
      rw [he] at hc'
      exact hc'
    refine ⟨hτc, ?_⟩
    intro g h
    have h1 : τ (g * h) * σ (g * h) = τ g * σ g * (action g) (τ h * σ h) := hm g h
    have h2 : σ (g * h) = σ g * (action g) (σ h) := hσm g h
    show τ (g * h) = τ g * (σ g * (action g) (τ h) * (σ g)⁻¹)
    rw [h2, map_mul] at h1
    have h3 : τ (g * h) * σ g = τ g * σ g * (action g) (τ h) := by
      apply mul_right_cancel (b := (action g) (σ h))
      rw [mul_assoc, h1, mul_assoc, mul_assoc, mul_assoc]
    have h4 : τ (g * h) = τ g * σ g * (action g) (τ h) * (σ g)⁻¹ :=
      eq_mul_inv_of_mul_eq h3
    rw [h4]
    simp only [mul_assoc]
  · funext g x
    simp [OMA.S_arxiv_2207_03642.twist, mul_assoc]

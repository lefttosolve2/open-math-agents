import OMAStatements.S_arxiv_2207_03642
import Mathlib

open OMA.S_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσc, hσm⟩ := hσ
  have tw : ∀ g x, twist (fun g => action g) σ g x = σ g * action g x * (σ g)⁻¹ :=
    fun _ _ => rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hτc, hτm⟩
    refine ⟨hτc.mul hσc, fun g h => ?_⟩
    dsimp only
    rw [hτm, hσm, tw, map_mul]
    group
  · rintro ⟨hc, hm⟩
    have hτc : Continuous τ := by
      have e : τ = fun g => (τ g * σ g) * (σ g)⁻¹ := by funext g; group
      rw [e]
      exact hc.mul hσc.inv
    refine ⟨hτc, fun g h => ?_⟩
    have h3 := hm g h
    dsimp only at h3 ⊢
    rw [hσm, map_mul] at h3
    rw [tw]
    calc τ (g * h) = (τ (g * h) * (σ g * action g (σ h))) * (σ g * action g (σ h))⁻¹ := by group
      _ = (τ g * σ g * (action g (τ h) * action g (σ h))) * (σ g * action g (σ h))⁻¹ := by
          rw [h3]
      _ = τ g * (σ g * action g (τ h) * (σ g)⁻¹) := by group
  · funext g x
    simp only [twist]
    group

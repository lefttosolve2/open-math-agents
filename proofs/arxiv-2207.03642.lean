import OMAStatements.S_arxiv_2207_03642

namespace OMA.P_arxiv_2207_03642

open OMA.S_arxiv_2207_03642

theorem solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  constructor
  · constructor
    · rintro ⟨hτ_cont, hτ_coc⟩
      refine ⟨hτ_cont.mul hσ.1, fun g h => ?_⟩
      have h1 := hτ_coc g h
      have h2 := hσ.2 g h
      unfold twist at h1
      dsimp only at h1 h2 ⊢
      rw [h1, h2, map_mul]
      group
    · rintro ⟨hτσ_cont, hτσ_coc⟩
      have hτ_cont : Continuous τ := by
        have h : τ = fun g => (τ g * σ g) * (σ g)⁻¹ := by ext g; group
        rw [h]
        exact hτσ_cont.mul hσ.1.inv
      refine ⟨hτ_cont, fun g h => ?_⟩
      unfold twist
      have h1 := hτσ_coc g h
      have h2 := hσ.2 g h
      dsimp only at h1 h2 ⊢
      rw [h2, map_mul] at h1
      calc τ (g * h) = (τ (g * h) * (σ g * action g (σ h))) * (σ g * action g (σ h))⁻¹ := by group
        _ = (τ g * σ g * (action g (τ h) * action g (σ h))) * (σ g * action g (σ h))⁻¹ := by
            rw [h1]
        _ = τ g * (σ g * action g (τ h) * (σ g)⁻¹) := by group
  · funext g x
    unfold twist
    group

end OMA.P_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main :=
  OMA.P_arxiv_2207_03642.solution

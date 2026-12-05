import OMAStatements.S_arxiv_2207_03642
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσc, hσm⟩ := hσ
  have hmul : ∀ g x y, action g (x * y) = action g x * action g y :=
    fun g x y => map_mul (action g) x y
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hτc, hτm⟩
    refine ⟨hτc.mul hσc, ?_⟩
    intro g h
    simp only [OMA.S_arxiv_2207_03642.twist] at hτm
    simp only [hτm, hσm, hmul]
    group
  · rintro ⟨hc, hm⟩
    refine ⟨?_, ?_⟩
    · have : τ = fun g => (τ g * σ g) * (σ g)⁻¹ := by funext g; group
      rw [this]; exact hc.mul hσc.inv
    · intro g h
      simp only [OMA.S_arxiv_2207_03642.twist]
      have h1 := hm g h
      simp only [hσm, hmul] at h1
      calc τ (g * h) = τ (g * h) * (σ g * action g (σ h)) * (σ g * action g (σ h))⁻¹ := by
            group
        _ = τ g * (σ g * action g (τ h) * (σ g)⁻¹) := by rw [h1]; group
  · funext g x
    simp only [OMA.S_arxiv_2207_03642.twist]
    group

import OMAStatements.S_arxiv_2201_02019

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019.main := by
  intro k hk
  refine ⟨?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6
    unfold OMA.S_arxiv_2201_02019.p
    constructor
    · intro h
      have hk' : (1 : ℤ) ≤ k := by omega
      have a1 : (j₁ : ℤ) ≤ k := by omega
      have a2 : (j₂ : ℤ) ≤ k := by omega
      have a3 : (i₁ : ℤ) ≤ 2 * j₁ := by omega
      have a4 : (i₂ : ℤ) ≤ 2 * j₂ := by omega
      have b1 : (0 : ℤ) ≤ i₁ := by omega
      have b2 : (0 : ℤ) ≤ i₂ := by omega
      set d : ℤ := (2 * (j₂ : ℤ) - i₂) - (2 * (j₁ : ℤ) - i₁) with hd
      have e : (i₁ : ℤ) - i₂ = (2 * (k : ℤ) + 1) * d := by rw [hd]; linarith
      have d0 : d = 0 := by
        rcases lt_trichotomy d 0 with hd0 | hd0 | hd0
        · nlinarith
        · exact hd0
        · nlinarith
      rw [d0] at e
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7
    unfold OMA.S_arxiv_2201_02019.p
    constructor
    · intro h
      have hk' : (1 : ℤ) ≤ k := by omega
      have a1 : (j₁ : ℤ) ≤ k + 1 := by omega
      have a2 : (j₂ : ℤ) ≤ k + 1 := by omega
      have a3 : (i₁ : ℤ) ≤ 2 * j₁ := by omega
      have a4 : (i₂ : ℤ) ≤ 2 * j₂ := by omega
      have a5 : (i₂ : ℤ) ≤ i₁ := by omega
      have b2 : (0 : ℤ) ≤ i₂ := by omega
      set d : ℤ := (2 * (j₂ : ℤ) - i₂) - (2 * (j₁ : ℤ) - i₁) with hd
      have e : (i₁ : ℤ) - i₂ = (2 * (k : ℤ) + 1) * d := by rw [hd]; linarith
      have d0 : d = 0 ∨ d = 1 := by
        have : 0 ≤ d := by nlinarith
        have : d < 2 := by nlinarith
        omega
      rcases d0 with d0 | d0 <;> rw [d0] at e <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · rfl
      · push_cast; ring
      · push_cast; ring

import OMAStatements.S_mo_382439
import Mathlib
open OMA.S_mo_382439 in
/-- Unfold the induced maps; the action axioms and centrality of the kernel give each identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_382439.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H P P_ξ _ _ π actG actH hπ h1 hact
    refine ⟨fun f hf => ⟨?_, ?_, ?_⟩, fun γ hγ1 hγ2 => ⟨?_, ?_⟩⟩
    · intro p g h; simp only [inducedAssocMap]; rw [hf, hact]
    · intro p h₁ h₂; simp only [inducedAssocMap]; rw [hact]
    · intro p; simp only [restrictBaseMap, inducedAssocMap]; rw [h1]
    · intro p g; simp only [restrictBaseMap]; rw [hγ1, ← hγ2, one_mul, mul_one]
    · intro p h; simp only [restrictBaseMap, inducedAssocMap]; rw [← hγ2, one_mul]
  · intro H P₁ P₂ P_ξ _ actH f₁ f₂ φ h1
    constructor
    · intro h p k; simp only [inducedAssocMap]; rw [h]
    · intro h p; have := h p 1; simp only [inducedAssocMap, h1] at this; exact this
  · intro G H P P_ξ _ _ π actG actH f hf hG1 hGact htr hfree hH1 hHfree hHtr hπ hne
    obtain ⟨p₀⟩ := hne
    have key : ∀ p₁ p₂ : P, f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂ := by
      intro p₁ p₂
      constructor
      · intro h
        obtain ⟨g, rfl⟩ := htr p₁ p₂
        refine ⟨g, ?_, rfl⟩
        rw [hf] at h
        have h' : actH (f p₁) (π g) = actH (f p₁) 1 := by rw [hH1]; exact h.symm
        exact hHfree _ _ _ _ h' rfl
      · rintro ⟨k, hk, rfl⟩
        rw [hf, hk, hH1]
    refine ⟨?_, key, ?_⟩
    · intro y
      obtain ⟨h, hh⟩ := hHtr (f p₀) y
      obtain ⟨g, rfl⟩ := hπ h
      exact ⟨actG p₀ g, by rw [hf, hh]⟩
    · intro ε hε hker y
      obtain ⟨h, hh⟩ := hHtr (f p₀) y
      obtain ⟨g, rfl⟩ := hπ h
      refine ⟨actG p₀ g, by rw [hf, hh], ?_, ?_⟩
      · intro heq
        apply hε
        apply hfree (actG p₀ g)
        rw [heq, hG1]
      · intro p
        have hy : f (actG p₀ g) = y := by rw [hf, hh]
        rw [← hy, eq_comm, key]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rcases (hker k).1 hk with rfl | rfl
          · left; rw [hG1]
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨1, by rw [(hker 1).2 (Or.inl rfl)], hG1 _⟩
          · exact ⟨ε, (hker ε).2 (Or.inr rfl), rfl⟩
  · intro I G H _ _ π g gT hπ hinv hg hgT
    have hc : ∀ α β γ, π (cechObstruction gT α β γ) = 1 := by
      intro α β γ
      simp only [cechObstruction, hπ, hinv, hgT, hg, mul_inv_cancel]
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro hcen α β γ δ
      have hcomm := hcen _ (gT α β) (hc β γ δ)
      simp only [cechObstruction] at hcomm ⊢
      calc gT β γ * gT γ δ * (gT β δ)⁻¹ * (gT α β * gT β δ * (gT α δ)⁻¹)
          = (gT β γ * gT γ δ * (gT β δ)⁻¹ * gT α β) * gT β δ * (gT α δ)⁻¹ := by group
        _ = (gT α β * (gT β γ * gT γ δ * (gT β δ)⁻¹)) * gT β δ * (gT α δ)⁻¹ := by rw [hcomm]
        _ = gT α β * gT β γ * (gT α γ)⁻¹ * (gT α γ * gT γ δ * (gT α δ)⁻¹) := by group
    · intro hcen lam hlam α β γ
      simp only [cechObstruction]
      have c1 := hcen (lam β γ) (gT α β) (hlam β γ)
      have c2 : ∀ z, lam α γ * z = z * lam α γ := fun z => hcen _ z (hlam α γ)
      have c3 : ∀ z, (lam α γ)⁻¹ * z = z * (lam α γ)⁻¹ := by
        intro z
        have := c2 z
        calc (lam α γ)⁻¹ * z = (lam α γ)⁻¹ * (z * lam α γ) * (lam α γ)⁻¹ := by group
          _ = (lam α γ)⁻¹ * (lam α γ * z) * (lam α γ)⁻¹ := by rw [this]
          _ = z * (lam α γ)⁻¹ := by group
      calc lam α β * gT α β * (lam β γ * gT β γ) * (lam α γ * gT α γ)⁻¹
          = lam α β * (gT α β * lam β γ) * gT β γ * (gT α γ)⁻¹ * (lam α γ)⁻¹ := by group
        _ = lam α β * (lam β γ * gT α β) * gT β γ * (gT α γ)⁻¹ * (lam α γ)⁻¹ := by rw [c1]
        _ = lam α β * lam β γ * ((lam α γ)⁻¹ * (gT α β * gT β γ * (gT α γ)⁻¹)) := by
            rw [c3]; group
        _ = lam α β * lam β γ * (lam α γ)⁻¹ * (gT α β * gT β γ * (gT α γ)⁻¹) := by group
    · simp only [cechObstruction, mul_inv_eq_one]

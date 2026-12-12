-- Upstream: statements/mo-382439.lean (declaration OMA.S_mo_382439.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_382439
import Mathlib

namespace OMA.S_mo_382439

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H P P_ξ _ _ π actG actH hπ h1 hact
    refine ⟨fun f hf => ⟨?_, ?_, ?_⟩, fun γ hγ1 hγ2 => ⟨?_, ?_⟩⟩
    · intro p g h
      simp only [inducedAssocMap, hf, hact]
    · intro p h₁ h₂
      simp only [inducedAssocMap, hact]
    · intro p
      simp only [restrictBaseMap, inducedAssocMap, h1]
    · intro p g
      simp only [restrictBaseMap, hγ1, ← hγ2, one_mul, mul_one]
    · intro p h
      simp only [restrictBaseMap, inducedAssocMap, ← hγ2, one_mul]
  · intro H P₁ P₂ P_ξ _ actH f₁ f₂ φ h1
    constructor
    · intro h p k
      simp only [inducedAssocMap, h]
    · intro h p
      have := h p 1
      simpa only [inducedAssocMap, h1] using this
  · intro G H P P_ξ _ _ π actG actH f hf hG1 hGa htr hfree hH1 hHfree hHtr hπ hP
    obtain ⟨p₀⟩ := hP
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨h, hh⟩ := hHtr (f p₀) y
      obtain ⟨g, rfl⟩ := hπ h
      exact ⟨actG p₀ g, by rw [hf, hh]⟩
    have hfib : ∀ p₁ p₂ : P, f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂ := by
      intro p₁ p₂
      constructor
      · intro h
        obtain ⟨g, rfl⟩ := htr p₁ p₂
        refine ⟨g, ?_, rfl⟩
        rw [hf] at h
        exact (hHfree (f p₁) (f p₁) (π g) 1 (by rw [hH1]; exact h.symm) rfl)
      · rintro ⟨k, hk, rfl⟩
        rw [hf, hk, hH1]
    refine ⟨hsurj, hfib, ?_⟩
    intro ε hε hker y
    obtain ⟨q, rfl⟩ := hsurj y
    refine ⟨q, rfl, ?_, ?_⟩
    · intro h
      apply hε
      apply hfree q
      rw [h, hG1]
    · intro p
      rw [eq_comm, hfib]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases (hker k).1 hk with rfl | rfl
        · left; exact hG1 q
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨1, (hker 1).2 (Or.inl rfl), hG1 _⟩
        · exact ⟨ε, (hker ε).2 (Or.inr rfl), rfl⟩
  · intro I G H _ _ π g gT hπ hinv hg hgT
    have hc : ∀ α β γ, π (cechObstruction gT α β γ) = 1 := by
      intro α β γ
      simp only [cechObstruction, hπ, hinv, hgT, hg, mul_inv_cancel]
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro hcent α β γ δ
      have e := hcent _ (gT α β) (hc β γ δ)
      simp only [cechObstruction] at e ⊢
      calc gT β γ * gT γ δ * (gT β δ)⁻¹ * (gT α β * gT β δ * (gT α δ)⁻¹)
          = (gT β γ * gT γ δ * (gT β δ)⁻¹ * gT α β) * gT β δ * (gT α δ)⁻¹ := by group
        _ = (gT α β * (gT β γ * gT γ δ * (gT β δ)⁻¹)) * gT β δ * (gT α δ)⁻¹ := by rw [e]
        _ = gT α β * gT β γ * (gT α γ)⁻¹ * (gT α γ * gT γ δ * (gT α δ)⁻¹) := by group
    · intro hcent lam hlam α β γ
      have e1 := hcent _ (gT α β) (hlam β γ)
      have hli : π (lam α γ)⁻¹ = 1 := by rw [hinv, hlam, inv_one]
      have e2 := hcent _ (gT α β * gT β γ * (gT α γ)⁻¹) hli
      simp only [cechObstruction] at ⊢
      calc lam α β * gT α β * (lam β γ * gT β γ) * (lam α γ * gT α γ)⁻¹
          = lam α β * (gT α β * lam β γ) * gT β γ * (gT α γ)⁻¹ * (lam α γ)⁻¹ := by group
        _ = lam α β * lam β γ * (gT α β * gT β γ * (gT α γ)⁻¹ * (lam α γ)⁻¹) := by rw [← e1]; group
        _ = lam α β * lam β γ * (lam α γ)⁻¹ * (gT α β * gT β γ * (gT α γ)⁻¹) := by rw [← e2]; group
    · simp only [cechObstruction, mul_inv_eq_one]

end OMA.S_mo_382439

theorem OMA.solution : type_of% @OMA.S_mo_382439.main := OMA.S_mo_382439.sb_main

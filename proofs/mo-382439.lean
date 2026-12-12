import OMAStatements.S_mo_382439

namespace OMA.P_mo_382439

open OMA.S_mo_382439

section FourParts

private theorem part1_bijection {G H P P_ξ : Type} [Group G] [Group H]
    (π : G → H) (actG : P → G → P) (actH : P_ξ → H → P_ξ)
    (_hpi : ∀ a b, π (a * b) = π a * π b)
    (hact1 : ∀ p, actH p 1 = p)
    (hact_mul : ∀ p h₁ h₂, actH (actH p h₁) h₂ = actH p (h₁ * h₂)) :
    (∀ (f : P → P_ξ), (∀ p g, f (actG p g) = actH (f p) (π g)) →
      (∀ p g h, inducedAssocMap actH f (actG p g) h = inducedAssocMap actH f p (π g * h)) ∧
      (∀ p h₁ h₂, inducedAssocMap actH f p (h₁ * h₂) =
        actH (inducedAssocMap actH f p h₁) h₂) ∧
      (∀ p, restrictBaseMap (inducedAssocMap actH f) p = f p)) ∧
    (∀ (γ : P → H → P_ξ),
      (∀ p g h, γ (actG p g) h = γ p (π g * h)) →
      (∀ p h₁ h₂, γ p (h₁ * h₂) = actH (γ p h₁) h₂) →
      (∀ p g, restrictBaseMap γ (actG p g) = actH (restrictBaseMap γ p) (π g)) ∧
      (∀ p h, inducedAssocMap actH (restrictBaseMap γ) p h = γ p h)) := by
  constructor
  · intro f hf
    refine ⟨?_, ?_, ?_⟩
    · intro p g h
      dsimp only [inducedAssocMap]
      rw [hf p g, hact_mul]
    · intro p h₁ h₂
      dsimp only [inducedAssocMap]
      rw [hact_mul]
    · intro p
      dsimp only [restrictBaseMap, inducedAssocMap]
      exact hact1 (f p)
  · intro γ hG hH
    refine ⟨?_, ?_⟩
    · intro p g
      dsimp only [restrictBaseMap]
      rw [hG p g 1, mul_one, ← one_mul (π g), hH p 1 (π g), one_mul]
    · intro p h
      dsimp only [inducedAssocMap, restrictBaseMap]
      rw [← hH p 1 h, one_mul]

private theorem part2_equiv {H P₁ P₂ P_ξ : Type} [Group H]
    (actH : P_ξ → H → P_ξ)
    (f₁ : P₁ → P_ξ) (f₂ : P₂ → P_ξ) (φ : P₁ → P₂)
    (hact1 : ∀ y, actH y 1 = y) :
    (∀ p, f₂ (φ p) = f₁ p) ↔
      (∀ p h, inducedAssocMap actH f₂ (φ p) h = inducedAssocMap actH f₁ p h) := by
  constructor
  · intro h p h0
    dsimp only [inducedAssocMap]
    rw [h p]
  · intro h p
    have hp := h p 1
    dsimp only [inducedAssocMap] at hp
    rwa [hact1, hact1] at hp

private theorem part3_torsor_cover {G H P P_ξ : Type} [Group G] [Group H]
    (π : G → H) (actG : P → G → P) (actH : P_ξ → H → P_ξ) (f : P → P_ξ)
    (hf : ∀ p g, f (actG p g) = actH (f p) (π g))
    (_hactG1 : ∀ p, actG p 1 = p)
    (_hactG_mul : ∀ p g₁ g₂, actG (actG p g₁) g₂ = actG p (g₁ * g₂))
    (hG_trans : ∀ p₁ p₂ : P, ∃ g : G, actG p₁ g = p₂)
    (hG_free : ∀ p g₁ g₂, actG p g₁ = actG p g₂ → g₁ = g₂)
    (hH1 : ∀ y : P_ξ, actH y 1 = y)
    (hH_free : ∀ y₁ y₂ : P_ξ, ∀ h₁ h₂ : H, actH y₁ h₁ = actH y₂ h₂ → y₁ = y₂ → h₁ = h₂)
    (hH_trans : ∀ y₁ y₂ : P_ξ, ∃ h : H, actH y₁ h = y₂)
    (hpi_surj : Function.Surjective π)
    (hP : Nonempty P) :
    Function.Surjective f ∧
    (∀ p₁ p₂ : P, f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂) ∧
    (∀ ε : G, ε ≠ 1 → (∀ k : G, π k = 1 ↔ k = 1 ∨ k = ε) →
      ∀ y : P_ξ, ∃ p₀ : P, f p₀ = y ∧ actG p₀ ε ≠ p₀ ∧
        (∀ p : P, f p = y ↔ p = p₀ ∨ p = actG p₀ ε)) := by
  have hsurj : Function.Surjective f := by
    intro y
    rcases hP with ⟨p₀⟩
    rcases hH_trans (f p₀) y with ⟨h, hh⟩
    rcases hpi_surj h with ⟨g, hg⟩
    refine ⟨actG p₀ g, ?_⟩
    rw [hf p₀ g, hg, hh]
  have hfiber : ∀ p₁ p₂ : P, f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂ := by
    intro p₁ p₂
    constructor
    · intro hfp
      rcases hG_trans p₁ p₂ with ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      have hact_eq : actH (f p₁) (π k) = actH (f p₁) 1 := by
        rw [← hf p₁ k, hk, hfp, hH1]
      exact hH_free (f p₁) (f p₁) (π k) 1 hact_eq rfl
    · rintro ⟨k, hk, rfl⟩
      rw [hf p₁ k, hk, hH1]
  refine ⟨hsurj, hfiber, ?_⟩
  intro ε hε hker y
  rcases hsurj y with ⟨p₀, hp₀⟩
  refine ⟨p₀, hp₀, ?_, ?_⟩
  · intro heq
    have : ε = 1 := hG_free p₀ ε 1 (by rw [heq, _hactG1])
    exact hε this
  · intro p
    constructor
    · intro hp
      have hfp : f p₀ = f p := hp₀.trans hp.symm
      rcases (hfiber p₀ p).mp hfp with ⟨k, hk, hpk⟩
      rcases (hker k).mp hk with rfl | rfl
      · left; rw [_hactG1] at hpk; exact hpk.symm
      · right; exact hpk.symm
    · rintro (rfl | rfl)
      · exact hp₀
      · rw [hf p₀ ε, (hker ε).mpr (Or.inr rfl), hH1, hp₀]

private theorem part4_cech_obstruction {I G H : Type} [Group G] [Group H]
    (π : G → H) (g : I → I → H) (gTilde : I → I → G)
    (hpi_mul : ∀ a b, π (a * b) = π a * π b)
    (hpi_inv : ∀ a, π a⁻¹ = (π a)⁻¹)
    (hg : ∀ α β γ, g α β * g β γ = g α γ)
    (hpi_lift : ∀ α β, π (gTilde α β) = g α β) :
    (∀ α β γ, π (cechObstruction gTilde α β γ) = 1) ∧
    ((∀ k z : G, π k = 1 → k * z = z * k) →
      ∀ α β γ δ,
        cechObstruction gTilde β γ δ * cechObstruction gTilde α β δ =
          cechObstruction gTilde α β γ * cechObstruction gTilde α γ δ) ∧
    ((∀ k z : G, π k = 1 → k * z = z * k) →
      ∀ (lam : I → I → G), (∀ α β, π (lam α β) = 1) →
        ∀ α β γ,
          cechObstruction (fun u v => lam u v * gTilde u v) α β γ =
            lam α β * lam β γ * (lam α γ)⁻¹ * cechObstruction gTilde α β γ) ∧
    ((∀ α β γ, cechObstruction gTilde α β γ = 1) ↔
      (∀ α β γ, gTilde α β * gTilde β γ = gTilde α γ)) := by
  have hker : ∀ α β γ, π (cechObstruction gTilde α β γ) = 1 := by
    intro α β γ
    dsimp only [cechObstruction]
    rw [hpi_mul, hpi_mul, hpi_inv, hpi_lift, hpi_lift, hpi_lift, hg, mul_inv_cancel]
  refine ⟨hker, ?_, ?_, ?_⟩
  · intro hcentral α β γ δ
    let c234 := cechObstruction gTilde β γ δ
    have hc234 : π c234 = 1 := hker β γ δ
    calc c234 * cechObstruction gTilde α β δ
        = c234 * (gTilde α β * gTilde β δ * (gTilde α δ)⁻¹) := rfl
      _ = (c234 * gTilde α β) * gTilde β δ * (gTilde α δ)⁻¹ := by
            simp only [mul_assoc]
      _ = (gTilde α β * c234) * gTilde β δ * (gTilde α δ)⁻¹ := by
            rw [hcentral c234 (gTilde α β) hc234]
      _ = gTilde α β * (gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹ * gTilde β δ) *
            (gTilde α δ)⁻¹ := by
            simp only [c234, cechObstruction, mul_assoc]
      _ = gTilde α β * (gTilde β γ * gTilde γ δ) * (gTilde α δ)⁻¹ := by
            rw [mul_assoc (gTilde β γ * gTilde γ δ) (gTilde β δ)⁻¹ (gTilde β δ),
              inv_mul_cancel, mul_one]
      _ = (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) *
            (gTilde α γ * gTilde γ δ * (gTilde α δ)⁻¹) := by
            simp only [mul_assoc]
            rw [← mul_assoc (gTilde α γ)⁻¹ (gTilde α γ), inv_mul_cancel, one_mul]
      _ = cechObstruction gTilde α β γ * cechObstruction gTilde α γ δ := rfl
  · intro hcentral lam hlam α β γ
    dsimp only [cechObstruction]
    rw [mul_inv_rev]
    have hlam_inv : π (lam α γ)⁻¹ = 1 := by
      rw [hpi_inv, hlam α γ, ← one_mul (1 : H)⁻¹, mul_inv_cancel]
    calc (lam α β * gTilde α β) * (lam β γ * gTilde β γ) *
            ((gTilde α γ)⁻¹ * (lam α γ)⁻¹)
        = lam α β * (gTilde α β * lam β γ) * gTilde β γ *
            (gTilde α γ)⁻¹ * (lam α γ)⁻¹ := by
            simp only [mul_assoc]
      _ = lam α β * (lam β γ * gTilde α β) * gTilde β γ *
            (gTilde α γ)⁻¹ * (lam α γ)⁻¹ := by
            rw [← hcentral (lam β γ) (gTilde α β) (hlam β γ)]
      _ = (lam α β * lam β γ) * ((gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) *
            (lam α γ)⁻¹) := by
            simp only [mul_assoc]
      _ = (lam α β * lam β γ) * ((lam α γ)⁻¹ *
            (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹)) := by
            rw [hcentral (lam α γ)⁻¹ (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) hlam_inv]
      _ = lam α β * lam β γ * (lam α γ)⁻¹ *
            (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) := by
            simp only [mul_assoc]
  · constructor
    · intro h α β γ
      have h1 := congrArg (· * gTilde α γ) (h α β γ)
      dsimp only [cechObstruction] at h1
      rwa [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h1
    · intro h α β γ
      dsimp only [cechObstruction]
      rw [h α β γ, mul_inv_cancel]

end FourParts

end OMA.P_mo_382439

theorem OMA.solution : type_of% @OMA.S_mo_382439.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H P P_ξ _ _ π actG actH hpi hact1 hact_mul
    exact OMA.P_mo_382439.part1_bijection π actG actH hpi hact1 hact_mul
  · intro H P₁ P₂ P_ξ _ actH f₁ f₂ φ hact1
    exact OMA.P_mo_382439.part2_equiv actH f₁ f₂ φ hact1
  · intro G H P P_ξ _ _ π actG actH f hf hactG1 hactG_mul hG_trans hG_free hH1 hH_free hH_trans hpi_surj hP
    exact OMA.P_mo_382439.part3_torsor_cover π actG actH f hf hactG1 hactG_mul hG_trans hG_free hH1 hH_free hH_trans hpi_surj hP
  · intro I G H _ _ π g gTilde hpi_mul hpi_inv hg hpi_lift
    exact OMA.P_mo_382439.part4_cech_obstruction π g gTilde hpi_mul hpi_inv hg hpi_lift

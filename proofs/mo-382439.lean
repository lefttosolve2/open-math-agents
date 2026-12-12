import OMAStatements.S_mo_382439
import Mathlib

/-!
All four parts are elementary manipulations with group actions.
Parts 1 and 2 unfold the two maps and use the action axioms. Part 3: surjectivity of `f`
follows from transitivity on the target and surjectivity of `π`; two points have the same
image iff they differ by an element of the kernel (freeness on the target). Part 4: the
obstruction is in the kernel, and the cocycle / re-lifting identities follow from the
centrality of the kernel by moving one kernel element across.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382439.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ actH _ h1 hact
    refine ⟨?_, ?_⟩
    · intro _ hf
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _
        simp only [OMA.S_mo_382439.inducedAssocMap]
        rw [hf, hact]
      · intro _ _ _
        simp only [OMA.S_mo_382439.inducedAssocMap]
        rw [hact]
      · intro _
        simp only [OMA.S_mo_382439.restrictBaseMap, OMA.S_mo_382439.inducedAssocMap]
        exact h1 _
    · intro _ hγ1 hγ2
      refine ⟨?_, ?_⟩
      · intro _ _
        simp only [OMA.S_mo_382439.restrictBaseMap]
        rw [hγ1, ← hγ2, mul_one, one_mul]
      · intro _ _
        simp only [OMA.S_mo_382439.restrictBaseMap, OMA.S_mo_382439.inducedAssocMap]
        rw [← hγ2, one_mul]
  · intro _ _ _ _ _ _ _ _ _ h1
    constructor
    · intro h _ _
      simp only [OMA.S_mo_382439.inducedAssocMap]
      rw [h]
    · intro h p
      have h2 := h p 1
      simp only [OMA.S_mo_382439.inducedAssocMap] at h2
      rwa [h1, h1] at h2
  · intro G _ P _ _ _ π actG actH f hf hG1 _ htrans hfree hH1 hHfree hHtrans hπ hne
    have key : ∀ p₁ p₂ : P, f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂ := by
      intro p₁ p₂
      constructor
      · intro h
        obtain ⟨g, hg⟩ := htrans p₁ p₂
        refine ⟨g, ?_, hg⟩
        have h2 : actH (f p₁) (π g) = actH (f p₁) 1 := by
          rw [← hf, hg, hH1, h]
        exact hHfree _ _ _ _ h2 rfl
      · rintro ⟨k, hk, rfl⟩
        rw [hf, hk, hH1]
    have surj : Function.Surjective f := by
      intro y
      obtain ⟨p0⟩ := hne
      obtain ⟨h, hh⟩ := hHtrans (f p0) y
      obtain ⟨g, rfl⟩ := hπ h
      exact ⟨actG p0 g, by rw [hf, hh]⟩
    refine ⟨surj, key, ?_⟩
    intro ε hε hker y
    obtain ⟨p₀, rfl⟩ := surj y
    refine ⟨p₀, rfl, ?_, ?_⟩
    · intro h
      exact hε (hfree p₀ ε 1 (by rw [h, hG1]))
    · intro p
      constructor
      · intro h
        obtain ⟨k, hk, rfl⟩ := (key p₀ p).mp h.symm
        rcases (hker k).mp hk with hk1 | hk1
        · left
          rw [hk1, hG1]
        · right
          rw [hk1]
      · intro h
        rcases h with h | h
        · rw [h]
        · rw [h]
          exact ((key p₀ (actG p₀ ε)).mpr ⟨ε, (hker ε).mpr (Or.inr rfl), rfl⟩).symm
  · intro _ _ _ _ _ π g gTilde hmul hinv hcoc hlift
    have hker : ∀ α β γ, π (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) = 1 := by
      intro α β γ
      rw [hmul, hmul, hinv, hlift, hlift, hlift, hcoc, mul_inv_cancel]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α β γ
      simp only [OMA.S_mo_382439.cechObstruction]
      exact hker α β γ
    · intro hc α β γ δ
      simp only [OMA.S_mo_382439.cechObstruction]
      have e := hc _ (gTilde α β) (hker β γ δ)
      calc gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹ *
            (gTilde α β * gTilde β δ * (gTilde α δ)⁻¹)
          = (gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹ * gTilde α β) * gTilde β δ *
              (gTilde α δ)⁻¹ := by group
        _ = (gTilde α β * (gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹)) * gTilde β δ *
              (gTilde α δ)⁻¹ := by rw [e]
        _ = gTilde α β * gTilde β γ * (gTilde α γ)⁻¹ *
              (gTilde α γ * gTilde γ δ * (gTilde α δ)⁻¹) := by group
    · intro hc lam hlam α β γ
      simp only [OMA.S_mo_382439.cechObstruction]
      have e1 := hc _ (gTilde α β) (hlam β γ)
      have e2 := hc _ (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) (hlam α γ)
      calc lam α β * gTilde α β * (lam β γ * gTilde β γ) * (lam α γ * gTilde α γ)⁻¹
          = lam α β * (gTilde α β * lam β γ) * gTilde β γ * (gTilde α γ)⁻¹ *
              (lam α γ)⁻¹ := by group
        _ = lam α β * (lam β γ * gTilde α β) * gTilde β γ * (gTilde α γ)⁻¹ *
              (lam α γ)⁻¹ := by rw [← e1]
        _ = lam α β * lam β γ * ((lam α γ)⁻¹ *
              (lam α γ * (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹))) * (lam α γ)⁻¹ := by group
        _ = lam α β * lam β γ * ((lam α γ)⁻¹ *
              (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹ * lam α γ)) * (lam α γ)⁻¹ := by rw [e2]
        _ = lam α β * lam β γ * (lam α γ)⁻¹ *
              (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) := by group
    · constructor
      · intro h α β γ
        have h2 := h α β γ
        simp only [OMA.S_mo_382439.cechObstruction] at h2
        exact mul_inv_eq_one.mp h2
      · intro h α β γ
        simp only [OMA.S_mo_382439.cechObstruction]
        exact mul_inv_eq_one.mpr (h α β γ)

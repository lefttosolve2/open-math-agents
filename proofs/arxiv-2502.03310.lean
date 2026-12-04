import OMAStatements.S_arxiv_2502_03310
import Mathlib

open OMA.S_arxiv_2502_03310

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let descend : G ⧸ H → G ⧸ H := Quotient.map' σ (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]; exact hH _ hab)
  let incl : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H :=
    Quotient.map' (fun k => (k : G)) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab)
  have hd : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := fun g => rfl
  have hi : ∀ g : fixedSubgroup σ, incl (QuotientGroup.mk g) = QuotientGroup.mk (g : G) :=
    fun g => rfl
  -- fixed point criterion
  have hfix : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk g ↔ coboundary σ g ∈ H := by
    intro g
    rw [hd, QuotientGroup.eq]
    constructor
    · intro h
      have := H.inv_mem h
      simpa [coboundary, mul_inv_rev] using this
    · intro h
      have := H.inv_mem h
      simpa [coboundary, mul_inv_rev] using this
  have hrange : ∀ g : G, QuotientGroup.mk g ∈ Set.range incl ↔
      coboundary σ g ∈ coboundary σ '' (H : Set G) := by
    intro g
    constructor
    · rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with
      | H k =>
        rw [hi, QuotientGroup.eq] at hq
        -- hq : k⁻¹ * g ∈ H ; k fixed
        refine ⟨((k : G)⁻¹ * g), hq, ?_⟩
        have hk : σ k = k := k.2
        simp only [coboundary, mul_inv_rev, inv_inv, map_mul, map_inv, hk]
        group
    · rintro ⟨h, hh, hcob⟩
      -- k := g * h⁻¹ is fixed
      have hk : σ (g * h⁻¹) = g * h⁻¹ := by
        simp only [coboundary] at hcob
        rw [map_mul, map_inv]
        have : σ g = g * (h⁻¹ * σ h) := by rw [hcob]; group
        rw [this]; group
      refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hk⟩, ?_⟩
      rw [hi, QuotientGroup.eq]
      show (g * h⁻¹)⁻¹ * g ∈ H
      simpa [mul_inv_rev, mul_assoc] using hh
  refine ⟨descend, incl, hd, ?_, hi, ?_, ?_⟩
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g => rw [hd, hd, hσ g]
  · intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
        rw [hi, hi, QuotientGroup.eq] at h
        rw [QuotientGroup.eq]
        exact h
  · constructor
    · intro hR
      apply Set.Subset.antisymm
      · rintro _ ⟨h, hh, rfl⟩
        refine ⟨?_, h, rfl⟩
        show h⁻¹ * σ h ∈ H
        exact H.mul_mem (H.inv_mem hh) (hH h hh)
      · rintro _ ⟨hc, g, rfl⟩
        have h1 : QuotientGroup.mk g ∈ {q | descend q = q} := (hfix g).mpr hc
        rw [← hR] at h1
        exact (hrange g).mp h1
    · intro hC
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        rw [Set.mem_setOf_eq, hfix, hrange]
        constructor
        · intro hm
          have : coboundary σ g ∈ (H : Set G) ∩ Set.range (coboundary σ) := by rw [← hC]; exact hm
          exact this.1
        · intro hm
          rw [hC]; exact ⟨hm, g, rfl⟩


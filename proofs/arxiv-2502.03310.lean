import OMAStatements.S_arxiv_2502_03310
import Mathlib

-- Problem: arxiv-2502.03310
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  have key : ∃ descend : G ⧸ H → G ⧸ H, ∃ includeFixed : OMA.S_arxiv_2502_03310.fixedSubgroup σ ⧸ H.comap (OMA.S_arxiv_2502_03310.fixedSubgroup σ).subtype → G ⧸ H, (∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g)) ∧ (∀ g : OMA.S_arxiv_2502_03310.fixedSubgroup σ, includeFixed (QuotientGroup.mk g) = QuotientGroup.mk (g : G)) := by
    have hrel : ∀ a b : G, QuotientGroup.leftRel H a b → QuotientGroup.leftRel H (σ a) (σ b) := by
      intro a b h
      rw [QuotientGroup.leftRel_apply] at h ⊢
      have h2 := hH _ h
      rwa [map_mul, map_inv] at h2
    have hrel2 : ∀ a b : OMA.S_arxiv_2502_03310.fixedSubgroup σ, QuotientGroup.leftRel (H.comap (OMA.S_arxiv_2502_03310.fixedSubgroup σ).subtype) a b → QuotientGroup.leftRel H (a : G) (b : G) := by
      intro a b h
      rw [QuotientGroup.leftRel_apply] at h ⊢
      exact h
    exact ⟨Quotient.map' σ (fun a b h => hrel a b h), Quotient.map' (fun a : OMA.S_arxiv_2502_03310.fixedSubgroup σ => (a : G)) (fun a b h => hrel2 a b h), fun g => rfl, fun g => rfl⟩
  obtain ⟨descend, includeFixed, hd, hi⟩ := key
  have hfix : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk g ↔ g⁻¹ * σ g ∈ H := by
    intro g
    rw [hd, QuotientGroup.eq]
    constructor
    · intro h
      have h2 := H.inv_mem h
      rwa [mul_inv_rev, inv_inv] at h2
    · intro h
      have h2 := H.inv_mem h
      rwa [mul_inv_rev, inv_inv] at h2
  have hrange : ∀ g : G, (QuotientGroup.mk g : G ⧸ H) ∈ Set.range includeFixed ↔ ∃ f : G, σ f = f ∧ f⁻¹ * g ∈ H := by
    intro g
    constructor
    · rintro ⟨q, hq⟩
      revert hq
      refine QuotientGroup.induction_on q (fun a => ?_)
      intro hq
      rw [hi, QuotientGroup.eq] at hq
      exact ⟨a, a.2, hq⟩
    · rintro ⟨f, hf, hfg⟩
      refine ⟨QuotientGroup.mk ⟨f, hf⟩, ?_⟩
      rw [hi, QuotientGroup.eq]
      exact hfg
  have hsub : Set.range includeFixed ⊆ {q | descend q = q} := by
    rintro _ ⟨q, rfl⟩
    refine QuotientGroup.induction_on q (fun a => ?_)
    show descend (includeFixed (QuotientGroup.mk a)) = includeFixed (QuotientGroup.mk a)
    rw [hi, hd]
    have ha : σ (a:G) = a := a.2
    rw [ha]
  refine ⟨descend, includeFixed, hd, ?_, hi, ?_, ?_⟩
  · intro q
    refine QuotientGroup.induction_on q (fun g => ?_)
    rw [hd, hd, hσ g]
  · intro q1 q2 h
    revert h
    refine QuotientGroup.induction_on q1 (fun a => ?_)
    refine QuotientGroup.induction_on q2 (fun b => ?_)
    intro h
    rw [hi, hi, QuotientGroup.eq] at h
    rw [QuotientGroup.eq]
    exact h
  · constructor
    · intro hEq
      apply Set.Subset.antisymm
      · rintro _ ⟨h, hh, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hh) (hH h hh), h, rfl⟩
      · rintro x ⟨hx, g, rfl⟩
        have h1 : (QuotientGroup.mk g : G ⧸ H) ∈ {q | descend q = q} := (hfix g).mpr hx
        rw [← hEq] at h1
        obtain ⟨f, hf, hfg⟩ := (hrange g).mp h1
        refine ⟨f⁻¹ * g, hfg, ?_⟩
        simp only [OMA.S_arxiv_2502_03310.coboundary, map_mul, map_inv, hf, mul_inv_rev, inv_inv]
        group
    · intro hEq
      apply Set.Subset.antisymm hsub
      intro q
      refine QuotientGroup.induction_on q (fun g => ?_)
      intro hq
      have h1 : g⁻¹ * σ g ∈ (H : Set G) ∩ Set.range (OMA.S_arxiv_2502_03310.coboundary σ) := ⟨(hfix g).mp hq, g, rfl⟩
      rw [← hEq] at h1
      obtain ⟨h, hh, hhg⟩ := h1
      have e : h⁻¹ * σ h = g⁻¹ * σ g := hhg
      rw [hrange]
      refine ⟨g * h⁻¹, ?_, ?_⟩
      · have e2 : σ g = g * (h⁻¹ * σ h) := by
          rw [e]
          group
        rw [map_mul, map_inv, e2]
        group
      · have e3 : (g * h⁻¹)⁻¹ * g = h := by group
        rw [e3]
        exact hh

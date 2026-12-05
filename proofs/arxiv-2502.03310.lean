import OMAStatements.S_arxiv_2502_03310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  have hcob : ∀ g : G, OMA.S_arxiv_2502_03310.coboundary σ g = g⁻¹ * σ g := fun g => rfl
  have hchar : ∀ g : G,
      ((QuotientGroup.mk (σ g) : G ⧸ H) = QuotientGroup.mk g) ↔ g⁻¹ * σ g ∈ H := by
    intro g
    rw [QuotientGroup.eq, ← Subgroup.inv_mem_iff]
    simp [mul_inv_rev]
  obtain ⟨descend, hdesc⟩ : ∃ descend : G ⧸ H → G ⧸ H,
      ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := by
    refine ⟨Quotient.map' σ ?_, fun g => rfl⟩
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    have := hH _ h
    simpa [map_mul, map_inv] using this
  obtain ⟨incl, hincl⟩ : ∃ incl : OMA.S_arxiv_2502_03310.fixedSubgroup σ ⧸
        H.comap (OMA.S_arxiv_2502_03310.fixedSubgroup σ).subtype → G ⧸ H,
      ∀ g : OMA.S_arxiv_2502_03310.fixedSubgroup σ,
        incl (QuotientGroup.mk g) = QuotientGroup.mk (g : G) := by
    refine ⟨Quotient.map' (fun x => (x : G)) ?_, fun g => rfl⟩
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    have h2 := Subgroup.mem_comap.1 h
    simpa using h2
  refine ⟨descend, incl, hdesc, ?_, hincl, ?_, ?_⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hdesc, hdesc, hσ g]
  · intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [hincl, hincl, QuotientGroup.eq] at hab
    rw [QuotientGroup.eq, Subgroup.mem_comap]
    simpa using hab
  · have hfixed : ∀ g : G,
        descend (QuotientGroup.mk g) = QuotientGroup.mk g ↔ g⁻¹ * σ g ∈ H := by
      intro g
      rw [hdesc]
      exact hchar g
    constructor
    · intro hrange
      apply Set.Subset.antisymm
      · rintro _ ⟨h, hh, rfl⟩
        refine ⟨?_, ⟨h, rfl⟩⟩
        rw [hcob]
        exact H.mul_mem (H.inv_mem hh) (hH h hh)
      · rintro x ⟨hx, g, rfl⟩
        rw [hcob] at hx
        have hmem : (QuotientGroup.mk g : G ⧸ H) ∈ Set.range incl := by
          rw [hrange]
          exact (hfixed g).2 hx
        obtain ⟨a, ha⟩ := hmem
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
        rw [hincl, QuotientGroup.eq] at ha
        refine ⟨(f : G)⁻¹ * g, ha, ?_⟩
        have hf : σ (f : G) = f := f.2
        rw [hcob, hcob]
        simp only [map_mul, map_inv, hf, mul_inv_rev, inv_inv]
        group
    · intro hEq
      apply Set.Subset.antisymm
      · rintro _ ⟨a, rfl⟩
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
        have hf : σ (f : G) = f := f.2
        show descend (incl (QuotientGroup.mk f)) = incl (QuotientGroup.mk f)
        rw [hincl, hdesc, hf]
      · intro q hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hg : g⁻¹ * σ g ∈ H := (hfixed g).1 hq
        have hin : OMA.S_arxiv_2502_03310.coboundary σ g ∈
            OMA.S_arxiv_2502_03310.coboundary σ '' (H : Set G) := by
          rw [hEq]
          exact ⟨hg, g, rfl⟩
        obtain ⟨h, hh, hhg⟩ := hin
        rw [hcob, hcob] at hhg
        have hσg : σ g = g * (h⁻¹ * σ h) := by rw [hhg, mul_inv_cancel_left]
        have hfix : σ (g * h⁻¹) = g * h⁻¹ := by
          rw [map_mul, map_inv, hσg]
          group
        refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hfix⟩, ?_⟩
        rw [hincl, QuotientGroup.eq]
        simpa using hh

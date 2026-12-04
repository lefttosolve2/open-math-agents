import OMAStatements.S_arxiv_2502_03310
import Mathlib

open OMA.S_arxiv_2502_03310 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  have hfix : ∀ f : G, f ∈ fixedSubgroup σ ↔ σ f = f := fun f => Iff.rfl
  refine ⟨Quotient.map' σ (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      rw [← map_inv, ← map_mul]; exact hH _ hab),
    Quotient.map' Subtype.val (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      simpa [Subgroup.mem_comap, Subgroup.mem_subgroupOf] using hab), fun g => rfl, ?_, fun g => rfl, ?_, ?_⟩
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg (fun x : G => (x : G ⧸ H)) (hσ g)
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
    change ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) at hab
    rw [QuotientGroup.eq] at hab ⊢
    simpa [Subgroup.mem_comap, Subgroup.mem_subgroupOf] using hab
  · -- key: mk g fixed iff coboundary g ∈ H
    have key : ∀ g : G, ((σ g : G) : G ⧸ H) = (g : G ⧸ H) ↔ coboundary σ g ∈ H := by
      intro g
      rw [QuotientGroup.eq, coboundary, ← H.inv_mem_iff]
      simp
    constructor
    · intro h
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hk) (hH k hk), k, rfl⟩
      · rintro ⟨hx, g, rfl⟩
        rw [Set.ext_iff] at h
        obtain ⟨q, hq⟩ := (h (g : G ⧸ H)).2 ((key g).2 hx)
        induction q using QuotientGroup.induction_on with
        | H f =>
        change ((f : G) : G ⧸ H) = (g : G ⧸ H) at hq
        rw [QuotientGroup.eq] at hq
        refine ⟨(f : G)⁻¹ * g, hq, ?_⟩
        have hf : σ (f : G) = f := (hfix _).1 f.2
        simp only [coboundary, map_mul, map_inv, hf]
        group
    · intro h
      apply Set.Subset.antisymm
      · rintro _ ⟨q, rfl⟩
        induction q using QuotientGroup.induction_on with
        | H f =>
        have hf : σ (f : G) = f := (hfix _).1 f.2
        change ((σ (f : G) : G) : G ⧸ H) = ((f : G) : G ⧸ H)
        rw [hf]
      · intro q hq
        induction q using QuotientGroup.induction_on with
        | H g =>
        change ((σ g : G) : G ⧸ H) = (g : G ⧸ H) at hq
        have hx := (key g).1 hq
        have hc : coboundary σ g ∈ coboundary σ '' (H : Set G) := by
          rw [h]; exact ⟨hx, g, rfl⟩
        obtain ⟨k, hk, hkg⟩ := hc
        have e : σ g = g * (k⁻¹ * σ k) := by
          rw [show k⁻¹ * σ k = g⁻¹ * σ g from hkg]; group
        refine ⟨((⟨g * k⁻¹, ?_⟩ : fixedSubgroup σ) : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype), ?_⟩
        · show σ (g * k⁻¹) = g * k⁻¹
          rw [map_mul, map_inv, e]; group
        · change ((g * k⁻¹ : G) : G ⧸ H) = (g : G ⧸ H)
          rw [QuotientGroup.eq]
          simpa using hk

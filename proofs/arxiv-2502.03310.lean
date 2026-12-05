import OMAStatements.S_arxiv_2502_03310
import Mathlib

/-!
`σ` descends to `G ⧸ H` since `σ H ⊆ H`, and the fixed subgroup maps injectively to `G ⧸ H`.
A coset `g H` is fixed iff `g⁻¹ σ g ∈ H`, and it comes from a fixed element iff
`g⁻¹ σ g = h⁻¹ σ h` for some `h ∈ H`. Both sides of the final equivalence say: whenever
`g⁻¹ σ g ∈ H`, it equals `h⁻¹ σ h` for some `h ∈ H`.
-/

open OMA.S_arxiv_2502_03310 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let descend : G ⧸ H → G ⧸ H := Quotient.map' σ (fun a b hab =>
    QuotientGroup.leftRel_apply.2 (by
      have := hH _ (QuotientGroup.leftRel_apply.1 hab)
      rwa [map_mul, map_inv] at this))
  have hd : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := fun _ => rfl
  let includeFixed : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H :=
    Quotient.map' Subtype.val (fun _ _ hab =>
      QuotientGroup.leftRel_apply.2 (Subgroup.mem_comap.1 (QuotientGroup.leftRel_apply.1 hab)))
  have hi : ∀ g : fixedSubgroup σ,
      includeFixed (QuotientGroup.mk g) = QuotientGroup.mk (g : G) := fun _ => rfl
  have F1 : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk g ↔ g⁻¹ * σ g ∈ H := by
    intro g
    rw [hd, eq_comm, QuotientGroup.eq]
  have F2 : ∀ g : G, (QuotientGroup.mk g : G ⧸ H) ∈ Set.range includeFixed ↔
      ∃ h ∈ H, g⁻¹ * σ g = h⁻¹ * σ h := by
    intro g
    constructor
    · rintro ⟨p, hp⟩
      revert hp
      refine QuotientGroup.induction_on p (fun f => ?_)
      intro hp
      rw [hi, QuotientGroup.eq] at hp
      have hf : σ f = f := f.2
      refine ⟨_, hp, ?_⟩
      rw [map_mul, map_inv, hf]
      group
    · rintro ⟨h, hh, he⟩
      have hs : σ g = g * (h⁻¹ * σ h) := by
        rw [← he]
        group
      have hfix : g * h⁻¹ ∈ fixedSubgroup σ := by
        change σ (g * h⁻¹) = g * h⁻¹
        rw [map_mul, map_inv, hs]
        group
      refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hfix⟩, ?_⟩
      rw [hi, QuotientGroup.eq]
      change (g * h⁻¹)⁻¹ * g ∈ H
      rw [show (g * h⁻¹)⁻¹ * g = h by group]
      exact hh
  have hP : ∀ h ∈ H, h⁻¹ * σ h ∈ H := fun h hh => H.mul_mem (H.inv_mem hh) (hH h hh)
  have L : Set.range includeFixed = {q | descend q = q} ↔
      ∀ g : G, g⁻¹ * σ g ∈ H → ∃ h ∈ H, g⁻¹ * σ g = h⁻¹ * σ h := by
    constructor
    · intro hR g hg
      have hm : (QuotientGroup.mk g : G ⧸ H) ∈ {q | descend q = q} := (F1 g).2 hg
      rw [← hR] at hm
      exact (F2 g).1 hm
    · intro hP'
      ext q
      refine QuotientGroup.induction_on q (fun g => ?_)
      change _ ↔ descend (QuotientGroup.mk g) = QuotientGroup.mk g
      rw [F2, F1]
      constructor
      · rintro ⟨h, hh, he⟩
        rw [he]
        exact hP h hh
      · exact hP' g
  have R : coboundary σ '' (H : Set G) = (H : Set G) ∩ Set.range (coboundary σ) ↔
      ∀ g : G, g⁻¹ * σ g ∈ H → ∃ h ∈ H, g⁻¹ * σ g = h⁻¹ * σ h := by
    constructor
    · intro hR g hg
      have hm : coboundary σ g ∈ (H : Set G) ∩ Set.range (coboundary σ) := ⟨hg, g, rfl⟩
      rw [← hR] at hm
      obtain ⟨h, hh, e⟩ := hm
      exact ⟨h, hh, e.symm⟩
    · intro hP'
      ext x
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨hP h hh, h, rfl⟩
      · rintro ⟨hx, g, rfl⟩
        obtain ⟨h, hh, e⟩ := hP' g hx
        exact ⟨h, hh, e.symm⟩
  refine ⟨descend, includeFixed, hd, ?_, hi, ?_, L.trans R.symm⟩
  · intro q
    refine QuotientGroup.induction_on q (fun g => ?_)
    change QuotientGroup.mk (σ (σ g)) = QuotientGroup.mk g
    rw [hσ g]
  · intro p q
    refine QuotientGroup.induction_on p (fun a => ?_)
    refine QuotientGroup.induction_on q (fun b => ?_)
    intro hab
    rw [hi, hi, QuotientGroup.eq] at hab
    rw [QuotientGroup.eq]
    exact Subgroup.mem_comap.2 hab

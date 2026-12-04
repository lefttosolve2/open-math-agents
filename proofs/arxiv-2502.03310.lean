import OMAStatements.S_arxiv_2502_03310
import Mathlib.Tactic.Group

open OMA.S_arxiv_2502_03310

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let F := fixedSubgroup σ
  let K := H.comap F.subtype
  let d : G ⧸ H → G ⧸ H := Quotient.lift (fun g => QuotientGroup.mk (σ g)) (by
    intro a b h
    have hm := QuotientGroup.eq.mp (Quotient.sound h)
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact hH _ hm)
  let j : F ⧸ K → G ⧸ H := Quotient.lift (fun g => QuotientGroup.mk (g : G)) (by
    intro a b h
    apply QuotientGroup.eq.mpr
    have hq : QuotientGroup.mk (s := K) a = QuotientGroup.mk (s := K) b := Quotient.sound h
    exact (QuotientGroup.eq (s := K)).mp hq)
  have hd (g : G) : d (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl
  have hj (g : F) : j (QuotientGroup.mk g) = QuotientGroup.mk (g : G) := rfl
  refine ⟨d, j, hd, ?_, hj, ?_, ?_⟩
  · intro q
    refine QuotientGroup.induction_on q fun g => ?_
    rw [hd, hd, hσ]
  · intro a b
    refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
    intro h
    rw [hj, hj] at h
    have hh : (x : G)⁻¹ * (y : G) ∈ H := QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr hh
  · let δ := coboundary σ
    have he (g : G) : d (QuotientGroup.mk g) = QuotientGroup.mk g ↔ δ g ∈ H := by
      rw [hd, eq_comm, QuotientGroup.eq]
      rfl
    constructor
    · intro hr
      apply Set.Subset.antisymm
      · rintro u ⟨h, hh, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hh) (hH h hh), ⟨h, rfl⟩⟩
      · rintro u ⟨hu, ⟨g, rfl⟩⟩
        have hfix : QuotientGroup.mk g ∈ Set.range j := by
          rw [hr]
          exact (he g).mpr hu
        obtain ⟨q, hq⟩ := hfix
        refine QuotientGroup.induction_on q (fun z hz => ?_) hq
        rw [hj] at hz
        let h := (z : G)⁻¹ * g
        have hh : h ∈ H := QuotientGroup.eq.mp hz
        have hg : (z : G) * h = g := by dsimp [h]; group
        have hf : σ (z : G) = z := z.property
        refine ⟨h, hh, ?_⟩
        calc
          δ h = δ ((z : G) * h) := by
            change h⁻¹ * σ h = ((z : G) * h)⁻¹ * σ ((z : G) * h)
            rw [map_mul σ (z : G) h, hf, mul_inv_rev]
            dsimp only [h]
            group
          _ = δ g := congrArg δ hg
    · intro hr
      apply Set.Subset.antisymm
      · rintro q ⟨s, rfl⟩
        refine QuotientGroup.induction_on s fun z => ?_
        change d (j (QuotientGroup.mk z)) = j (QuotientGroup.mk z)
        rw [hj,hd, show σ (z : G) = z from z.property]
      · intro q
        refine QuotientGroup.induction_on q fun g hg => ?_
        have hp : δ g ∈ δ '' (H : Set G) := by
          rw [hr]
          exact ⟨(he g).mp hg, ⟨g, rfl⟩⟩
        obtain ⟨h, hh, hδ⟩ := hp
        have hδ' : h⁻¹ * σ h = g⁻¹ * σ g := hδ
        have hx : σ g = g * (h⁻¹ * σ h) := by rw [hδ']; group
        have hf : σ (g * h⁻¹) = g * h⁻¹ := by rw [map_mul, map_inv, hx]; group
        let z : F := ⟨g * h⁻¹, hf⟩
        refine ⟨QuotientGroup.mk z, ?_⟩
        rw [hj]
        apply QuotientGroup.eq.mpr
        change (g*h⁻¹)⁻¹*g ∈ H
        have hk : (g*h⁻¹)⁻¹*g = h := by group
        change h ∈ H at hh
        rwa [hk]

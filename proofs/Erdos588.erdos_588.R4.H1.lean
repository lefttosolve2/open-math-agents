import OMAReductions.R_Erdos588_erdos_588_R4
import Mathlib

/-!
# Proof of Erdos588.erdos_588.R4.H1

Proves collinear `k`-block extraction and the exact pair-packing bound
`k * (k - 1) * ℒ.card ≤ S.card * (S.card - 1)` for `Erdos588.erdos_588.R4`:

1. For each line `L ∈ linesWithPointsFor k (S : Set ℝ²)`, `L = affineSpan ℝ {a, b}`
   for some `a ≠ b ∈ S` and `((L : Set ℝ²) ∩ S).ncard = k`. Setting
   `B_L = S.filter (· ∈ L)` yields a `k`-element collinear subset of `S`.
2. **Line recovery from two points**: If `p ≠ q` both lie on `L = affineSpan ℝ {a, b}`,
   then `affineSpan ℝ {p, q} = L` (since both are 1-dimensional affine subspaces with
   `affineSpan ℝ {p, q} ≤ L`, or directly via `AffineSubspace.eq_of_direction_eq` /
   `Submodule.eq_of_le_of_finrank_eq`). Hence `L ↦ B_L` is injective on
   `linesWithPointsFor k (S : Set ℝ²)` (as `B_L.card = k ≥ 2`), and any two distinct
   blocks `B₁ ≠ B₂ ∈ ℒ` intersect in at most 1 point.
3. **Pair packing**: Because distinct blocks `B₁ ≠ B₂ ∈ ℒ` share at most 1 point, their
   ordered-pair sets `B.offDiag ⊆ S.offDiag` are pairwise disjoint, giving
   `k * (k - 1) * ℒ.card = ∑ B ∈ ℒ, B.offDiag.card = (ℒ.biUnion Finset.offDiag).card
     ≤ S.offDiag.card = S.card * (S.card - 1)`.
-/

open EuclideanGeometry Finset Set
open scoped Classical

namespace OMA.P_Erdos588_erdos_588_R4_H1

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have hdir_le : (affineSpan ℝ ({p, q} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hdir_pq : (affineSpan ℝ ({p, q} : Set ℝ²)).direction = Submodule.span ℝ {q -ᵥ p} := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  have hdir_ab : (affineSpan ℝ ({a, b} : Set ℝ²)).direction = Submodule.span ℝ {b -ᵥ a} := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  have hfr_pq : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [hdir_pq]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)
  have hfr_ab : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [hdir_ab]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab.symm)
  have hdir_eq : (affineSpan ℝ ({p, q} : Set ℝ²)).direction =
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfr_pq.trans hfr_ab.symm)
  ext x
  refine ⟨fun hx => hle hx, fun hx => ?_⟩
  have h1 : x -ᵥ p ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    AffineSubspace.vsub_mem_direction hx hp
  rw [← hdir_eq] at h1
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction h1 (subset_affineSpan ℝ _ (Set.mem_insert p _))

end OMA.P_Erdos588_erdos_588_R4_H1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R4.H1 := by
  classical
  unfold OMA.R_Erdos588_erdos_588_R4.H1
  intro k S hk _hnc
  let Lset : Set (AffineSubspace ℝ ℝ²) := linesWithPointsFor k (S : Set ℝ²)
  let blockOf : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  let ℒ : Finset (Finset ℝ²) :=
    (S.powersetCard k).filter (fun B => ∃ L ∈ Lset, B = blockOf L)
  have hblock_card : ∀ L ∈ Lset, (blockOf L).card = k := by
    intro L hL
    have hfin : ((L : Set ℝ²) ∩ (S : Set ℝ²)).Finite := S.finite_toSet.inter_of_right _
    have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = k := hL.2
    rw [Set.ncard_eq_toFinset_card _ hfin] at hnc
    have heq : blockOf L = hfin.toFinset := by
      ext p
      simp [blockOf, Set.mem_inter_iff, and_comm]
    rw [heq, hnc]
  have hblock_mem : ∀ L ∈ Lset, blockOf L ∈ ℒ := by
    intro L hL
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hblock_card L hL⟩,
      ⟨L, hL, rfl⟩⟩
  have hline_recover : ∀ L ∈ Lset, ∀ p ∈ blockOf L, ∀ q ∈ blockOf L, p ≠ q →
      affineSpan ℝ ({p, q} : Set ℝ²) = L := by
    intro L hL p hp q hq hpq
    obtain ⟨a, _, b, _, hab, rfl⟩ := hL.1
    exact OMA.P_Erdos588_erdos_588_R4_H1.affineSpan_pair_eq_of_mem hab hpq
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  -- Part 1: Injectivity of `blockOf` on `Lset` gives `Lset.ncard ≤ ℒ.card`.
  have hinj : Set.InjOn blockOf Lset := by
    intro L₁ hL₁ L₂ hL₂ hBeq
    have h1lt : 1 < (blockOf L₁).card := by rw [hblock_card L₁ hL₁]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
    have h1 := hline_recover L₁ hL₁ p hp q hq hpq
    have h2 := hline_recover L₂ hL₂ p (hBeq ▸ hp) q (hBeq ▸ hq) hpq
    exact h1.symm.trans h2
  have hLset_card : Lset.ncard ≤ ℒ.card := by
    have hmaps : Set.MapsTo blockOf Lset (ℒ : Set (Finset ℝ²)) := fun L hL =>
      Finset.mem_coe.mpr (hblock_mem L hL)
    have hle := Set.ncard_le_ncard_of_injOn blockOf hmaps hinj ℒ.finite_toSet
    simpa [Set.ncard_coe_finset] using hle
  -- Part 2: Each `B ∈ ℒ` is a `k`-element collinear subset of `S`.
  have hℒ_col : ∀ B ∈ ℒ, B ⊆ S ∧ B.card = k ∧ Collinear ℝ (B : Set ℝ²) := by
    intro B hB
    obtain ⟨hBpow, L, hL, rfl⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.mp hBpow
    refine ⟨hBS, hBc, ?_⟩
    obtain ⟨a, _, b, _, _, rfl⟩ := hL.1
    have hsub : (blockOf (affineSpan ℝ ({a, b} : Set ℝ²)) : Set ℝ²) ⊆
        (affineSpan ℝ ({a, b} : Set ℝ²) : Set ℝ²) := by
      intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hcol_line : Collinear ℝ (affineSpan ℝ ({a, b} : Set ℝ²) : Set ℝ²) := by
      rw [collinear_iff_of_mem (subset_affineSpan ℝ _ (Set.mem_insert a _))]
      refine ⟨b -ᵥ a, fun x hx => ?_⟩
      have hdir : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
        AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ _ (Set.mem_insert a _))
      rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hdir
      obtain ⟨r, hr⟩ := hdir
      exact ⟨r, by rw [← vsub_vadd x a, ← hr]⟩
    exact hcol_line.subset hsub
  -- Part 3: Pairwise intersections of distinct blocks have size ≤ 1.
  have hℒ_inter : ∀ B₁ ∈ ℒ, ∀ B₂ ∈ ℒ, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1 := by
    intro B₁ hB₁ B₂ hB₂ hne
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨_, L₁, hL₁, rfl⟩ := Finset.mem_filter.mp hB₁
    obtain ⟨_, L₂, hL₂, rfl⟩ := Finset.mem_filter.mp hB₂
    have h1 := hline_recover L₁ hL₁ p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1 hpq
    have h2 := hline_recover L₂ hL₂ p (Finset.mem_inter.mp hp).2 q (Finset.mem_inter.mp hq).2 hpq
    have hLeq : L₁ = L₂ := h1.symm.trans h2
    exact hne (congrArg blockOf hLeq)
  -- Part 4: Pair packing `k * (k - 1) * ℒ.card ≤ S.card * (S.card - 1)`.
  have hpack : k * (k - 1) * ℒ.card ≤ S.card * (S.card - 1) := by
    have hdisj : (ℒ : Set (Finset ℝ²)).PairwiseDisjoint Finset.offDiag := by
      intro B₁ hB₁ B₂ hB₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq hpq1 hpq2
      have h1 := Finset.mem_offDiag.mp hpq1
      have h2 := Finset.mem_offDiag.mp hpq2
      have hsub : ({pq.1, pq.2} : Finset ℝ²) ⊆ B₁ ∩ B₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
        · exact Finset.mem_inter.mpr ⟨h1.2.1, h2.2.1⟩
      have h2le : 2 ≤ (B₁ ∩ B₂).card := by
        calc 2 = ({pq.1, pq.2} : Finset ℝ²).card := (Finset.card_pair h1.2.2).symm
          _ ≤ (B₁ ∩ B₂).card := Finset.card_le_card hsub
      have hle1 := hℒ_inter B₁ hB₁ B₂ hB₂ hne
      omega
    have hsub_off : ℒ.biUnion Finset.offDiag ⊆ S.offDiag := by
      intro pq hpq
      obtain ⟨B, hB, hpqB⟩ := Finset.mem_biUnion.mp hpq
      have hBS := (hℒ_col B hB).1
      have h := Finset.mem_offDiag.mp hpqB
      exact Finset.mem_offDiag.mpr ⟨hBS h.1, hBS h.2.1, h.2.2⟩
    have hsq : ∀ m : ℕ, m * (m - 1) = m * m - m := fun m => by
      rw [Nat.mul_sub_left_distrib, mul_one]
    calc k * (k - 1) * ℒ.card
        = ∑ _B ∈ ℒ, k * (k - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ B ∈ ℒ, B.offDiag.card := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Finset.offDiag_card, (hℒ_col B hB).2.1, hsq]
      _ = (ℒ.biUnion Finset.offDiag).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.offDiag.card := Finset.card_le_card hsub_off
      _ = S.card * (S.card - 1) := by rw [Finset.offDiag_card, hsq]
  exact ⟨ℒ, hLset_card, hℒ_col, hℒ_inter, hpack⟩

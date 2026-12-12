import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1
open Finset
-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R1
-- Credit: @weed1231
-- The helper lemmas four_points, line_through, pencil_bound and pair_bound below are the merged
-- lemmas of reduction Erdos101.erdos_101.R1 by ubuwaits, reproduced because a proof file may only
-- import its own reduction.

open EuclideanGeometry
open scoped Classical

namespace OMA.WeedPairCount

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  classical
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := mem_filter.mp hM
    apply disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := mem_erase.mp hqL
    have hqM' := (mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := mem_filter.mp hL
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := mem_erase.mp hq
    exact mem_erase.mpr ⟨hne, (mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := card_le_card hsub
    _ = S.card - 1 := card_erase_of_mem hp

lemma pair_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  classical
  have hcount : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = A.card * 4 := by
    simp [sum_congr rfl (fun L hL => four_points (hA L hL))]
  calc
    12 * A.card = 3 * (A.card * 4) := by omega
    _ = 3 * ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := by rw [← hcount, hs]
    _ = ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card := mul_sum ..
    _ ≤ ∑ _p ∈ S, (S.card - 1) := sum_le_sum fun p hp => pencil_bound hA hp
    _ = S.card * (S.card - 1) := by simp

end OMA.WeedPairCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1.H1 := by
  intro S D hD
  exact OMA.WeedPairCount.pair_bound hD

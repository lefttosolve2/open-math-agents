import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib

namespace OMAE101PairCount

open EuclideanGeometry
open scoped Classical

lemma four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_eq {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pencil_le {S : Finset ℝ²} {D : Finset (AffineSubspace ℝ ℝ²)}
    (hD : ∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (D.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let P := D.filter (fun L => p ∈ L)
  let f := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L hL M hM hne
    obtain ⟨hLD, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMD, hpM⟩ := Finset.mem_filter.mp hM
    refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_eq (hD L hLD) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_eq (hD M hMD) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ P, (f L).card = 3 := fun L hL => by
    obtain ⟨hLD, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_pts (hD L hLD)]
  have hsub : P.biUnion f ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc 3 * P.card = ∑ L ∈ P, (f L).card := by simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (P.biUnion f).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

theorem bound_12 : ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * D.card ≤ S.card * (S.card - 1) := by
  intro S D hD
  have hsum : ∑ p ∈ S, 3 * (D.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ S, (S.card - 1) :=
    Finset.sum_le_sum fun p hp => pencil_le hD hp
  have hdc : ∑ p ∈ S, (D.filter (fun L => p ∈ L)).card = ∑ L ∈ D, (S.filter (fun p => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∑ L ∈ D, (S.filter (fun p => p ∈ L)).card = 4 * D.card := by
    rw [Finset.sum_congr rfl (fun L hL => four_pts (hD L hL)), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← Finset.mul_sum, hdc, h4, Finset.sum_const, smul_eq_mul] at hsum
  omega

end OMAE101PairCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R2_H2_R1.H1 :=
  OMAE101PairCount.bound_12

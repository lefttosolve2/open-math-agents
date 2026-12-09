import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2
import Mathlib
open Function

/-!
# Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H1

Shortened from the previously accepted proof by removing declarations it does not use.
-/


namespace Scratch101R1H2R2H2R3

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

theorem h1_steiner_four_lines :
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * S.card - S.card := by
  intro S A hA
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [offDiag_card _, card_inter_eq_four (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [onFun]
    rw [disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := mem_offDiag.1 hpq1
    obtain ⟨hp2, hq2, _⟩ := mem_offDiag.1 hpq2
    exact hne (line_eq_of_two_pts (hA L1 (mem_coe.1 hL1))
      (hA L2 (mem_coe.1 hL2)) hpq_ne
      (mem_filter.1 hp1).2 (mem_filter.1 hq1).2
      (mem_filter.1 hp2).2 (mem_filter.1 hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := mem_biUnion.1 hpq
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hm
    exact mem_offDiag.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [card_biUnion hdisj, sum_congr rfl hF12, sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := card_le_card hsub
    _ = S.card * S.card - S.card := offDiag_card S

end Scratch101R1H2R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H1 := Scratch101R1H2R2H2R3.h1_steiner_four_lines

import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R3.H1

Distinct four-point lines in `A` through `p ∈ W` intersect only at `p`, so their remaining
triples in `S \ {p}` are pairwise disjoint subsets of the collinear-4-line neighborhood of `p`,
yielding `3 * A.card ≤ |N(p)|` and hence `3 * η * |S| ≤ |N(p)|`.

Credit: @DPS0340
-/

namespace ProofR1H1R3H2R3H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H1 := by
  intro η _ S W hWS hstars p hpW
  obtain ⟨A, hAcard, hA⟩ := hstars p hpW
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun r => r ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    refine Finset.disjoint_left.mpr fun r hrL hrM => ?_
    obtain ⟨hrp, hrLS⟩ := Finset.mem_erase.mp hrL
    have hrMS := (Finset.mem_erase.mp hrM).2
    have hEqL := OMA.R_Erdos101_erdos_101_R1.line_through (hA L hL).2 (hA L hL).1
      (Finset.mem_filter.mp hrLS).2 hrp.symm
    have hEqM := OMA.R_Erdos101_erdos_101_R1.line_through (hA M hM).2 (hA M hM).1
      (Finset.mem_filter.mp hrMS).2 hrp.symm
    exact hne (hEqL.symm.trans hEqM)
  have hcard3 : ∀ L ∈ A, (others L).card = 3 := by
    intro L hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hWS hpW, (hA L hL).1⟩),
      OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL).2]
  have hsub : A.biUnion others ⊆
      S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²)) := by
    intro r hr
    obtain ⟨L, hLA, hrL⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hrp, hrLS⟩ := Finset.mem_erase.mp hrL
    obtain ⟨hrS, hrLin⟩ := Finset.mem_filter.mp hrLS
    have hline : line[ℝ, p, r] = L :=
      OMA.R_Erdos101_erdos_101_R1.line_through (hA L hLA).2 (hA L hLA).1 hrLin hrp.symm
    exact Finset.mem_filter.mpr ⟨hrS, hrp, hline ▸ (hA L hLA).2⟩
  have hnat : 3 * A.card ≤
      (S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card := by
    calc 3 * A.card = ∑ L ∈ A, (others L).card := by
          simp [Finset.sum_congr rfl hcard3, mul_comm]
      _ = (A.biUnion others).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hreal : 3 * (A.card : ℝ) ≤
      ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
    exact_mod_cast hnat
  nlinarith

end ProofR1H1R3H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H1 :=
  ProofR1H1R3H2R3H1.h1

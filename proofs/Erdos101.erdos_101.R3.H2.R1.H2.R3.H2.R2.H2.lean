import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

-- four_points and line_through are lemmas of the reduction Erdos101.erdos_101.R3.H2.R1 (an imported ancestor).
open OMA.R_Erdos101_erdos_101_R3_H2_R1 (four_points line_through)

theorem pencil {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²}
    [DecidablePred fun L : AffineSubspace ℝ ℝ² => p ∈ L] (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hT : ∀ L ∈ A.filter (fun L => p ∈ L), (T L).card = 3 := by
    intro L hL
    rw [Finset.mem_filter] at hL
    have hm : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hL.2⟩
    simp only [T]
    rw [Finset.card_erase_of_mem hm, four_points (hA L hL.1)]
  have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ L' ∈ A.filter (fun L => p ∈ L),
      L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.mem_filter] at hL hL'
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq hq'
    exact hne ((line_through (hA L hL.1) hL.2 hq.2.2 (Ne.symm hq.1)).symm.trans
      (line_through (hA L' hL'.1) hL'.2 hq'.2.2 (Ne.symm hq'.1)))
  have hsub : (A.filter (fun L => p ∈ L)).biUnion T ⊆ S.erase p := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨L, _, hq⟩ := hq
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨hq.1, hq.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hp] at hcard
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H2 := by
  intro S A hA
  classical
  refine ⟨?_, fun p hp => OMA.Fable.pencil hA hp⟩
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := A)
    (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  have h4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 :=
    fun L hL => OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hA L hL)
  rw [h, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

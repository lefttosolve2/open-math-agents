import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H2

1. Apply `focal_web_coord_card` to each pair of distinct focal vertices.
2. Take `A0` as the union of the non-focal stars over all `p ∈ W`; bipartite incidence double
   counting against the four-point cap per line yields `(η * |S| - 3) * |W| ≤ 4 * |A0|`.

Credit: @DPS0340
-/

namespace ProofR1H1R3H2R2H2

open EuclideanGeometry
open scoped Classical

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H2 := by
  intro η _ S W hWS q1 q2 q3 hnc hside hstars
  obtain ⟨hne12, hne23, hne31⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_vertices_pairwise_ne hnc
  refine ⟨OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_web_coord_card hne12 (fun p hp => (hside p hp).1),
    OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_web_coord_card hne23 (fun p hp => (hside p hp).2.1),
    OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_web_coord_card hne31 (fun p hp => (hside p hp).2.2), ?_⟩
  let star : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun p =>
    if hp : p ∈ W then Classical.choose (hstars p hp) else ∅
  have hstar_spec : ∀ p (hp : p ∈ W), η * (S.card : ℝ) - 3 ≤ ((star p).card : ℝ) ∧
      ∀ L ∈ star p, p ∈ L ∧ q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    simpa [star, hp] using Classical.choose_spec (hstars p hp)
  let A0 : Finset (AffineSubspace ℝ ℝ²) := W.biUnion star
  have hA0 : ∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hpW, hLp⟩ := Finset.mem_biUnion.mp hL
    exact (hstar_spec p hpW).2 L hLp |>.2
  have hbc : ∑ p ∈ W, (A0.filter (fun L => p ∈ L)).card =
      ∑ L ∈ A0, (W.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  have hupper : ∑ L ∈ A0, (W.filter (fun p => p ∈ L)).card ≤ 4 * A0.card := by
    calc ∑ L ∈ A0, (W.filter (fun p => p ∈ L)).card
        ≤ ∑ L ∈ A0, (S.filter (fun p => p ∈ L)).card :=
          Finset.sum_le_sum fun L _ => Finset.card_le_card (Finset.filter_subset_filter _ hWS)
      _ = ∑ _L ∈ A0, 4 := Finset.sum_congr rfl fun L hL =>
          OMA.R_Erdos101_erdos_101_R1.four_points (hA0 L hL).2.2.2
      _ = 4 * A0.card := by simp [mul_comm]
  have hlower : (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤
      ∑ p ∈ W, ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
    calc (η * (S.card : ℝ) - 3) * (W.card : ℝ)
        = ∑ _p ∈ W, (η * (S.card : ℝ) - 3) := by simp; ring
      _ ≤ ∑ p ∈ W, ((star p).card : ℝ) := Finset.sum_le_sum fun p hp => (hstar_spec p hp).1
      _ ≤ ∑ p ∈ W, ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hsub : star p ⊆ A0.filter (fun L => p ∈ L) := fun L hL =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hL⟩, ((hstar_spec p hp).2 L hL).1⟩
          exact_mod_cast Finset.card_le_card hsub
  have hupperR : (∑ p ∈ W, ((A0.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * (A0.card : ℝ) := by
    have hnat : ∑ p ∈ W, (A0.filter (fun L => p ∈ L)).card ≤ 4 * A0.card := hbc.symm ▸ hupper
    exact_mod_cast hnat
  exact ⟨A0, hA0, hlower.trans hupperR⟩

end ProofR1H1R3H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H2 :=
  ProofR1H1R3H2R2H2.h2

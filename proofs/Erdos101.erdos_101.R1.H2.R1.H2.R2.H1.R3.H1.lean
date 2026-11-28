import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R3.H1

Every `L ∈ B` contains at least one point from each of `X`, `Y`, and `Z`. Bipartite incidence
double counting over `B × X`, `B × Y`, and `B × Z` gives the three lower bounds.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H1R3H1

open EuclideanGeometry
open scoped Classical

private lemma sum_ge_card {P : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hmeet : ∀ L ∈ B, ∃ p ∈ P, p ∈ L) :
    B.card ≤ ∑ p ∈ P, (B.filter (fun L => p ∈ L)).card := by
  have hbc : ∑ L ∈ B, (P.filter (fun p => p ∈ L)).card =
      ∑ p ∈ P, (B.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  rw [← hbc]
  calc B.card = ∑ _L ∈ B, 1 := by simp
    _ ≤ ∑ L ∈ B, (P.filter (fun p => p ∈ L)).card := by
        refine Finset.sum_le_sum fun L hL => ?_
        obtain ⟨p, hpP, hpL⟩ := hmeet L hL
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hpL⟩⟩

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H1 := by
  intro X Y Z B hB
  refine ⟨sum_ge_card fun L hL => ?_, sum_ge_card fun L hL => ?_, sum_ge_card fun L hL => ?_⟩
  · obtain ⟨x, hx, y, _, _, _, _, _, _, hLxy, _⟩ := hB L hL
    exact ⟨x, hx, hLxy ▸ left_mem_affineSpan_pair ℝ x y⟩
  · obtain ⟨x, _, y, hy, _, _, _, _, _, hLxy, _⟩ := hB L hL
    exact ⟨y, hy, hLxy ▸ right_mem_affineSpan_pair ℝ x y⟩
  · obtain ⟨_, _, _, _, z, hz, _, _, _, _, hzL⟩ := hB L hL
    exact ⟨z, hz, hzL⟩

end ProofR1H2R1H2R2H1R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H1 :=
  ProofR1H2R1H2R2H1R3H1.h1

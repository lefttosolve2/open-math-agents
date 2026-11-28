import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H1

1. Apply `focal_pencil_upper_bound` at each of the three focal vertices `q1, q2, q3`.
2. For each `p ∈ W`, any line `L ∈ A` through `p` and some `q_i` equals `line[ℝ, q_i, p]`
   since `p ≠ q_i`, so removing at most 3 lines from `A` leaves a star `A'` of at least
   `η * |S| - 3` four-point lines avoiding `{q1, q2, q3}`.

Credit: @DPS0340
-/

namespace ProofR1H1R3H2R2H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H1 := by
  intro η _ S W _ q1 q2 q3 hq1 hq2 hq3 _ hweb hstars
  refine ⟨OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_pencil_upper_bound hq1 (fun p hp => (hweb p hp).2.2.2.1),
    OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_pencil_upper_bound hq2 (fun p hp => (hweb p hp).2.2.2.2.1),
    OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_pencil_upper_bound hq3 (fun p hp => (hweb p hp).2.2.2.2.2), ?_⟩
  intro p hp
  obtain ⟨A, hAcard, hA⟩ := hstars p hp
  obtain ⟨hp1, hp2, hp3⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_vertex_ne_of_not_mem_side
    (hweb p hp).1 (hweb p hp).2.1 (hweb p hp).2.2.1
  let A' := A.filter (fun L => q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L)
  have hbad : A \ A' ⊆ ({line[ℝ, q1, p], line[ℝ, q2, p], line[ℝ, q3, p]} : Finset (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨hLA, hnot⟩ := Finset.mem_sdiff.mp hL
    have hor : q1 ∈ L ∨ q2 ∈ L ∨ q3 ∈ L := by
      by_contra hnone
      apply hnot
      exact Finset.mem_filter.mpr ⟨hLA, fun h => hnone (Or.inl h),
        fun h => hnone (Or.inr (Or.inl h)), fun h => hnone (Or.inr (Or.inr h))⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hor with hq1L | hq2L | hq3L
    · left
      exact (OMA.R_Erdos101_erdos_101_R1.line_through (hA L hLA).2 hq1L (hA L hLA).1 hp1.symm).symm
    · right; left
      exact (OMA.R_Erdos101_erdos_101_R1.line_through (hA L hLA).2 hq2L (hA L hLA).1 hp2.symm).symm
    · right; right
      exact (OMA.R_Erdos101_erdos_101_R1.line_through (hA L hLA).2 hq3L (hA L hLA).1 hp3.symm).symm
  have hbad_card : (A \ A').card ≤ 3 := by
    calc (A \ A').card ≤ ({line[ℝ, q1, p], line[ℝ, q2, p], line[ℝ, q3, p]} : Finset _).card :=
          Finset.card_le_card hbad
      _ ≤ 3 := by
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hsplit : (A \ A').card + A'.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
  have hA'card : η * (S.card : ℝ) - 3 ≤ (A'.card : ℝ) := by
    have hnat : A.card ≤ A'.card + 3 := by omega
    have hreal : (A.card : ℝ) ≤ (A'.card : ℝ) + 3 := by exact_mod_cast hnat
    linarith
  refine ⟨A', hA'card, fun L hL => ?_⟩
  obtain ⟨hLA, h1, h2, h3⟩ := Finset.mem_filter.mp hL
  exact ⟨(hA L hLA).1, h1, h2, h3, (hA L hLA).2⟩

end ProofR1H1R3H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H1 :=
  ProofR1H1R3H2R2H1.h1

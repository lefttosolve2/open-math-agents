import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2.H1

Every quadruple `q ∈ Q` has two distinct lines `line[ℝ, x₁, y₁] ≠ line[ℝ, x₂, y₂]` concurrent at
some `z ∈ W`. Any two distinct common points `z₁ ≠ z₂` would force both lines to equal
`line[ℝ, z₁, z₂]`, so the center fibers over `z ∈ W` are pairwise disjoint and partition `Q`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H2R2H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro U V W
  dsimp only
  let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let fib : ℝ² → Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := fun z =>
    Q.filter (fun q =>
      z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  have hunion : Q = W.biUnion fib := by
    ext q
    simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨_, _, _, _, z, hzW, hz1, hz2, hz3, hz4, hzL1, hzL2⟩ := Finset.mem_filter.mp hq
      exact ⟨z, hzW, hq, hz1, hz2, hz3, hz4, hzL1, hzL2⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hdisj : (W : Set ℝ²).PairwiseDisjoint fib := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqQ, _, _, _, _, hz1L1, hz1L2⟩ := Finset.mem_filter.mp hq1
    obtain ⟨_, _, _, _, _, hz2L1, hz2L2⟩ := Finset.mem_filter.mp hq2
    have hLne : line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] := (Finset.mem_filter.mp hqQ).2.2.2.1
    have h1eq := OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.line_eq_of_mem_of_mem rfl hz1L1 hz2L1 hne
    have h2eq := OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.line_eq_of_mem_of_mem rfl hz1L2 hz2L2 hne
    exact hLne (h1eq.symm.trans h2eq)
  change Q.card = ∑ z ∈ W, (fib z).card
  rw [hunion, Finset.card_biUnion hdisj]

end ProofR1H2R1H2R3H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H1 :=
  ProofR1H2R1H2R3H2R2H1.h1

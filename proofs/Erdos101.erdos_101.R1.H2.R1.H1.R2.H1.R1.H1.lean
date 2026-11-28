import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H1`

If `v.1 = v.2`, then any point `z ≠ v.1` lying on both `line[ℝ, u.1, v.1]` and
`line[ℝ, u.2, v.2]` forces both lines to equal `line[ℝ, z, v.1]`, contradicting distinctness.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro S v hv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  rintro ⟨z, _, _, _, _, hzv1, _, _, hne, hz1, hz2⟩
  apply hne
  have h1 : line[ℝ, z, v.1] = line[ℝ, u.1, v.1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hz1 (right_mem_affineSpan_pair ℝ u.1 v.1) hzv1
  have h2 : line[ℝ, z, v.1] = line[ℝ, u.2, v.2] := by
    rw [hv] at hzv1 ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hz2 (right_mem_affineSpan_pair ℝ u.2 v.2) hzv1
  exact h1.symm.trans h2

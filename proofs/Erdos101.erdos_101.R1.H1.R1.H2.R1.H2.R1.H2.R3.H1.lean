import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

theorem tri_lines (p q v1 v2 w : ℝ²) (hpq : p ≠ q) (hwv1 : w ≠ v1)
    (hwl : w ∉ line[ℝ, p, q]) (hw1 : w ∈ line[ℝ, p, v1]) (hw2 : w ∈ line[ℝ, q, v2]) :
    v1 ≠ v2 ∧ v1 ∉ line[ℝ, p, q] ∧ v2 ∉ line[ℝ, p, q] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst h
    have e1 : line[ℝ, w, v1] = line[ℝ, p, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hw1 (right_mem_affineSpan_pair ℝ p v1) hwv1
    have e2 : line[ℝ, w, v1] = line[ℝ, q, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hw2 (right_mem_affineSpan_pair ℝ q v1) hwv1
    have hpm : p ∈ line[ℝ, w, v1] := by rw [e1]; exact left_mem_affineSpan_pair ℝ p v1
    have hqm : q ∈ line[ℝ, w, v1] := by rw [e2]; exact left_mem_affineSpan_pair ℝ q v1
    have e3 : line[ℝ, p, q] = line[ℝ, w, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpm hqm hpq
    apply hwl
    rw [e3]
    exact left_mem_affineSpan_pair ℝ w v1
  · intro h
    exact hwl (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q) h hw1)
  · intro h
    exact hwl (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ p q) h hw2)

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro F p q v1 v2 w _ _ hpq _ _ _ hwv1 _ hwl hw1 hw2
  exact W3Aux.tri_lines p q v1 v2 w hpq hwv1 hwl hw1 hw2

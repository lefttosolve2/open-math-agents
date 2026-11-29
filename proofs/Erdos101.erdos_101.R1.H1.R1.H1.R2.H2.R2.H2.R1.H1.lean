import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1
import Mathlib

namespace OMAProof55558H1

open EuclideanGeometry
open scoped Classical Finset

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro S A hA hsum
  refine ⟨?_, fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound hA hp⟩
  rw [← hsum]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

end OMAProof55558H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := OMAProof55558H1.main

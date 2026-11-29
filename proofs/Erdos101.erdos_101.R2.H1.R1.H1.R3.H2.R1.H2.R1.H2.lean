import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

namespace OMAProof59850H2
open EuclideanGeometry
open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro S _ A hA L hL
  obtain ⟨_, h⟩ := hA L hL
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe]; exact and_comm
  rw [← Set.ncard_coe_finset, he]
  exact h

end OMAProof59850H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H2 := OMAProof59850H2.main

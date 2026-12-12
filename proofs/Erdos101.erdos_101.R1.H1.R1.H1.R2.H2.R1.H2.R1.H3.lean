import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

namespace OMAProof59465H3
open EuclideanGeometry

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1.H3 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1,
    fun p hp => ⟨p 1, ?_⟩⟩
  have h := hS p hp
  ext i; fin_cases i <;> simp <;> linarith

end OMAProof59465H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1.H3 := OMAProof59465H3.main

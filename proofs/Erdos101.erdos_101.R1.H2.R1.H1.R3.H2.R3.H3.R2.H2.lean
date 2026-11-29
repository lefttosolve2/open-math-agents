import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2
import Mathlib

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2.H2 := by
  intro S
  refine ((S ×ˢ S).finite_toSet.image (fun e => line[ℝ, e.1, e.2])).subset ?_
  intro L hL
  rcases hL.1 with ⟨a, ha, b, hb, _, rfl⟩
  exact ⟨(a, b), by simp [ha, hb], rfl⟩

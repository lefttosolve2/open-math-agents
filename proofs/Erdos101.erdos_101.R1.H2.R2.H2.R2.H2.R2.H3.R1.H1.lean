import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1
import Mathlib
namespace OMAProof83958H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H1 := by
  intro c S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty ℝ ℝ²
  rw [collinear_iff_of_mem hp₀]
  refine ⟨EuclideanSpace.single 1 1, fun p hp => ⟨p 1 - p₀ 1, ?_⟩⟩
  apply r2_ext
  · simp [hS p hp, hS p₀ hp₀]
  · simp

end OMAProof83958H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H1 := OMAProof83958H1.main

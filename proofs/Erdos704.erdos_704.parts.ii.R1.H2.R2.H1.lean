import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R2
import Mathlib

namespace OMASolutionErdos704H1
open Erdos704

-- A third-radius cover of the bounded cube gives a finite proper coloring.
theorem cube_finite_aux (n r : ℕ) : ∃ k,
    ((unitDistanceGraph n).induce {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}
  have hb : S ⊆ Metric.closedBall 0 (Real.sqrt ((n:ℝ)*r^2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Fin n, (r:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hx i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
        exact pow_le_pow_left₀ hi.1 hi.2.le 2
      _ = _ := by simp
  have ht := (isCompact_closedBall (0:E) (Real.sqrt ((n:ℝ)*r^2))).totallyBounded.subset hb
  obtain ⟨t,htfin,htCov⟩ := Metric.totallyBounded_iff.mp ht (1/3) (by norm_num)
  have chooseCenter (x : S) : ∃ z : t, dist x.val z.val < 1/3 := by
    have hx := htCov x.property
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z,hz,hw⟩ := hx
    exact ⟨⟨z,hz⟩,hw⟩
  let := htfin.fintype
  let C : ((unitDistanceGraph n).induce S).Coloring t :=
    SimpleGraph.Coloring.mk (fun x => (chooseCenter x).choose) (by
      intro x y hxy he
      have hx := (chooseCenter x).choose_spec
      have hy := (chooseCenter y).choose_spec
      rw [he] at hx
      have tr := dist_triangle x.val (chooseCenter y).choose.val y.val
      rw [dist_comm (chooseCenter y).choose.val y.val] at tr
      change dist x.val y.val = 1 at hxy
      linarith)
  exact ⟨_,C.colorable⟩

end OMASolutionErdos704H1

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.H1 := by
  intro n r
  exact OMASolutionErdos704H1.cube_finite_aux n r

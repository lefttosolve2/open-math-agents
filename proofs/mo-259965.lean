import OMAStatements.S_mo_259965
import Mathlib

namespace X259965
open Matrix
open scoped Matrix.Norms.L2Operator

theorem opF {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc (∑ i, ‖(toEuclideanLin A x) i‖ ^ 2)
      ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Real.norm_eq_abs, sq_abs]
        rw [toEuclideanLin_apply]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
    _ = _ := by rw [← Finset.sum_mul]

end X259965

open X259965 Matrix in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  intro n N _
  intro S T ω
  have htr : ‖Nᵀ‖ = ‖N‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  refine ⟨?_, ?_⟩
  · calc ‖S‖ = ‖(1 / 2 : ℝ)‖ * ‖N + Nᵀ‖ := norm_smul _ _
      _ ≤ ‖(1 / 2 : ℝ)‖ * (‖N‖ + ‖Nᵀ‖) := by gcongr; exact norm_add_le _ _
      _ = ‖N‖ := by rw [htr]; norm_num; ring
  · have hNST : N = S + T := by
      ext i j; simp [S, T]; ring
    have hT : ∀ i j, T j i = - T i j := by
      intro i j; simp [T]; ring
    have hω : ω = ∑ i, ∑ j, T i j ^ 2 := by
      simp only [ω, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT i j]; ring
    calc ‖N‖ = ‖S + T‖ := by rw [← hNST]
      _ ≤ ‖S‖ + ‖T‖ := norm_add_le _ _
      _ ≤ ‖S‖ + Real.sqrt ω := by rw [hω]; gcongr; exact opF T

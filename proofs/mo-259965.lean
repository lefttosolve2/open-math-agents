import OMAStatements.S_mo_259965
open OMA.S_mo_259965
open Matrix
open scoped Matrix.Norms.L2Operator
namespace OMAAux_S_mo_259965

theorem main_aux : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ),
    (Nᵀ * N).trace = 1 →
    let S := (1 / 2 : ℝ) • (N + Nᵀ)
    let T := (1 / 2 : ℝ) • (N - Nᵀ)
    let ω := -(T * T).trace
    ‖S‖ ≤ ‖N‖ ∧ ‖N‖ ≤ ‖S‖ + Real.sqrt ω  := by
  intro n N _ S T ω
  have ht : ‖N.transpose‖ = ‖N‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  constructor
  · show ‖(1 / 2 : ℝ) • (N + N.transpose)‖ ≤ ‖N‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have := norm_add_le N N.transpose
    rw [ht] at this
    linarith
  · have hN : N = S + T := by
      show N = (1 / 2 : ℝ) • (N + N.transpose) + (1 / 2 : ℝ) • (N - N.transpose)
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hanti : ∀ i j, T j i = - T i j := by
      intro i j
      show (1/2 : ℝ) * (N j i - N i j) = -((1/2) * (N i j - N j i))
      ring
    have hω : ω = ∑ i, ∑ j, T i j ^ 2 := by
      show -Matrix.trace (T * T) = _
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hanti i j]; ring
    have hF : ‖T‖ ≤ Real.sqrt (∑ i, ∑ j, T i j ^ 2) := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i _ => ?_)
      simp only [Real.norm_eq_abs, sq_abs]
      show (∑ j, T i j * x j) ^ 2 ≤ (∑ j, T i j ^ 2) * ∑ j, x j ^ 2
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [hω]
    conv_lhs => rw [hN]
    exact (norm_add_le S T).trans (by linarith)
end OMAAux_S_mo_259965

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by exact @OMAAux_S_mo_259965.main_aux

import OMAStatements.S_mo_259965

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace OMA.X_mo_259965

theorem normBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)
  change ‖v‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j)),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact sum_mul_sq_le_sq_mul_sq univ (A i) (WithLp.ofLp x)

end OMA.X_mo_259965

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  intro n N _
  let S := (1 / 2 : ℝ) • (N + Nᵀ)
  let T := (1 / 2 : ℝ) • (N - Nᵀ)
  change ‖S‖ ≤ ‖N‖ ∧ ‖N‖ ≤ ‖S‖ + Real.sqrt (-(T * T).trace)
  have htr : ‖Nᵀ‖ = ‖N‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using N.l2_opNorm_conjTranspose
  have hsum : S + T = N := by
    ext i j
    simp [S, T]
    ring
  have hskew : Tᵀ = -T := by
    ext i j
    simp [T]
    ring
  have htrace : -(T * T).trace = ∑ i, ∑ j, (T i j) ^ 2 := by
    calc
      _ = (T * Tᵀ).trace := by
        rw [hskew, mul_neg, Matrix.trace_neg]
      _ = _ := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  constructor
  · rw [show ‖S‖ = (1 / 2 : ℝ) * ‖N + Nᵀ‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]]
    calc
      _ ≤ (1 / 2 : ℝ) * (‖N‖ + ‖Nᵀ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = _ := by rw [htr]; ring
  · calc
      ‖N‖ = ‖S + T‖ := by rw [hsum]
      _ ≤ ‖S‖ + ‖T‖ := norm_add_le _ _
      _ ≤ _ := by rw [htrace]; exact add_le_add_right (OMA.X_mo_259965.normBound T) _

import OMAStatements.S_mo_259965

-- Credit: @Oceanswave

/-!
# L2 operator norm vs symmetric part and skew Frobenius norm (MO 259965)

For a real square matrix `N` with symmetric part `S = (1 / 2) • (N + Nᵀ)` and skew-symmetric
part `T = (1 / 2) • (N - Nᵀ)`:
1. Since `‖Nᵀ‖ = ‖Nᴴ‖ = ‖N‖` in the L2 operator norm, `‖S‖ ≤ (1 / 2) (‖N‖ + ‖Nᵀ‖) = ‖N‖`.
2. Since `N = S + T` and `Tᵀ = -T`, we have `ω = -(T * T).trace = (T * Tᵀ).trace = ∑ i, ∑ j, (T i j)^2`.
   By Cauchy-Schwarz, `‖T‖ ≤ √ω`, whence `‖N‖ ≤ ‖S‖ + ‖T‖ ≤ ‖S‖ + √ω`.
-/

namespace OMA.P_mo_259965

open Matrix
open scoped Matrix.Norms.L2Operator

lemma l2_opNorm_le_frobenius {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    ‖T‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2) := by
  have hF_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hF_nonneg, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) T x) i = ∑ j : Fin n, T i j * x j := rfl
  rw [hmul]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => T i j) (fun j => x j)

lemma l2_opNorm_symm_skew_bounds (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ) :
    let S := (1 / 2 : ℝ) • (N + Nᵀ)
    let T := (1 / 2 : ℝ) • (N - Nᵀ)
    let ω := -(T * T).trace
    ‖S‖ ≤ ‖N‖ ∧ ‖N‖ ≤ ‖S‖ + Real.sqrt ω := by
  dsimp only
  set S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (N + Nᵀ)
  set T : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (N - Nᵀ)
  set ω : ℝ := -(T * T).trace
  have hS_le : ‖S‖ ≤ ‖N‖ := by
    calc
      ‖S‖ = ‖(1 / 2 : ℝ)‖ * ‖N + Nᵀ‖ := norm_smul (1 / 2 : ℝ) (N + Nᵀ)
      _ ≤ (1 / 2 : ℝ) * (‖N‖ + ‖Nᵀ‖) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le N Nᵀ) (by norm_num)
      _ = ‖N‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial N, Matrix.l2_opNorm_conjTranspose N]
        ring
  have hN_eq : N = S + T := by
    ext i j
    simp only [S, T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hT_skew : Tᵀ = -T := by
    ext i j
    simp only [T, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have hω_eq : ω = ∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2 := by
    calc
      ω = (-(T * T)).trace := (Matrix.trace_neg (T * T)).symm
      _ = (T * (-T)).trace := by rw [mul_neg]
      _ = (T * Tᵀ).trace := by rw [hT_skew]
      _ = ∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hN_le : ‖N‖ ≤ ‖S‖ + Real.sqrt ω := by
    calc
      ‖N‖ = ‖S + T‖ := by rw [hN_eq]
      _ ≤ ‖S‖ + ‖T‖ := norm_add_le S T
      _ ≤ ‖S‖ + Real.sqrt ω := by
        rw [hω_eq]
        exact add_le_add le_rfl (l2_opNorm_le_frobenius T)
  exact ⟨hS_le, hN_le⟩

end OMA.P_mo_259965

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := fun n N _ =>
  OMA.P_mo_259965.l2_opNorm_symm_skew_bounds n N

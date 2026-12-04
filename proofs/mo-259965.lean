import OMAStatements.S_mo_259965
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The L2 operator norm of a real square matrix is at most its Frobenius norm. -/
lemma OMA.l2_opNorm_le_frobenius_aux (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  intro n N _ S T ω
  have hT : ‖Nᵀ‖ = ‖N‖ := by
    have h := Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) N
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  constructor
  · have hS : ‖S‖ = (1 / 2) * ‖N + Nᵀ‖ := by
      change ‖(1 / 2 : ℝ) • (N + Nᵀ)‖ = (1 / 2) * ‖N + Nᵀ‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc ‖S‖ = (1 / 2) * ‖N + Nᵀ‖ := hS
      _ ≤ (1 / 2) * (‖N‖ + ‖Nᵀ‖) := by gcongr; exact norm_add_le _ _
      _ = ‖N‖ := by rw [hT]; ring
  · have hN : N = S + T := by
      ext i j
      simp [S, T]
      ring
    have hω : ω = ∑ i, ∑ j, T i j ^ 2 := by
      simp only [ω, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : T j i = - T i j := by
        simp [T]
        ring
      rw [hji]
      ring
    have hTn : ‖T‖ ≤ Real.sqrt ω := by
      rw [hω]
      exact OMA.l2_opNorm_le_frobenius_aux n T
    calc ‖N‖ = ‖S + T‖ := by rw [← hN]
      _ ≤ ‖S‖ + ‖T‖ := norm_add_le _ _
      _ ≤ ‖S‖ + Real.sqrt ω := by gcongr

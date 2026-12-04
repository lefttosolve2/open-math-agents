import OMAStatements.S_mo_259965

-- Problem: Relationship between the eigenvalues of a matrix and its symmetric or antisymmetric part
-- Upstream: formal-conjectures statements/mo-259965.lean:0 (declaration OMA.S_mo_259965.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`‖Nᵀ‖ = ‖N‖` for the L2 operator norm, so `‖S‖ ≤ (‖N‖ + ‖Nᵀ‖)/2 = ‖N‖`.
`N = S + T` gives `‖N‖ ≤ ‖S‖ + ‖T‖`, and `‖T‖` is at most the Frobenius norm
(row-wise Cauchy–Schwarz), which for the skew part is `√(-tr(T T)) = √ω`.
-/

namespace OMA.MO259965
open Matrix
open scoped Matrix.Norms.L2Operator

theorem opNorm_le_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j)^2) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
  simp only [Real.norm_eq_abs, sq_abs]
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hcs

theorem transpose_norm {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) : ‖Nᵀ‖ = ‖N‖ := by
  have := Matrix.l2_opNorm_conjTranspose N
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem solution_main' : type_of% @OMA.S_mo_259965.main := by
  intro n N _ S T ω
  have hS : ‖S‖ ≤ ‖N‖ := by
    simp only [S]
    rw [norm_smul]
    have h1 := norm_add_le N Nᵀ
    rw [transpose_norm] at h1
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith
  have hNST : N = S + T := by
    simp only [S, T]
    rw [← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hω : ω = ∑ i, ∑ j, (T i j)^2 := by
    simp only [ω, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  refine ⟨hS, ?_⟩
  calc ‖N‖ = ‖S + T‖ := by rw [← hNST]
    _ ≤ ‖S‖ + ‖T‖ := norm_add_le _ _
    _ ≤ ‖S‖ + Real.sqrt ω := by
        rw [hω]
        linarith [opNorm_le_frob T]

end OMA.MO259965

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := OMA.MO259965.solution_main'

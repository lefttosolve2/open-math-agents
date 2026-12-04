import OMAStatements.S_mo_259965

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

private lemma l2_opNorm_transpose_le {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    ‖Nᵀ‖ ≤ ‖N‖ := by
  let LN : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) N
  let LNT : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Nᵀ
  have hN_norm : ‖LN‖ = ‖N‖ := (Matrix.l2_opNorm_def N).symm
  have hNT_norm : ‖LNT‖ = ‖Nᵀ‖ := (Matrix.l2_opNorm_def Nᵀ).symm
  rw [← hNT_norm, ← hN_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg LN)
  intro x
  set u : EuclideanSpace ℝ (Fin n) := LNT x
  have hu_apply : ∀ i : Fin n, u.ofLp i = ∑ j : Fin n, N j i * x.ofLp j := by
    intro i
    change (Nᵀ *ᵥ x.ofLp) i = _
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hNu_apply : ∀ j : Fin n, (LN u).ofLp j = ∑ i : Fin n, N j i * u.ofLp i := by
    intro j
    change (N *ᵥ u.ofLp) j = _
    simp [Matrix.mulVec, dotProduct]
  have hadj : ⟪u, u⟫_ℝ = ⟪x, LN u⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc
      ∑ i : Fin n, u.ofLp i * u.ofLp i
          = ∑ i : Fin n, (∑ j : Fin n, N j i * x.ofLp j) * u.ofLp i :=
            Finset.sum_congr rfl fun i _ => congrArg (· * u.ofLp i) (hu_apply i)
      _ = ∑ i : Fin n, ∑ j : Fin n, N j i * x.ofLp j * u.ofLp i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
      _ = ∑ j : Fin n, ∑ i : Fin n, N j i * x.ofLp j * u.ofLp i := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin n, N j i * u.ofLp i) * x.ofLp j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, (LN u).ofLp j * x.ofLp j :=
            Finset.sum_congr rfl fun j _ => congrArg (· * x.ofLp j) (hNu_apply j).symm
  have hsq : ‖u‖ ^ 2 ≤ ‖x‖ * (‖LN‖ * ‖u‖) := by
    calc
      ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
      _ = ⟪x, LN u⟫_ℝ := hadj
      _ ≤ ‖x‖ * ‖LN u‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖LN‖ * ‖u‖) := by
        gcongr
        exact LN.le_opNorm u
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact mul_nonneg (norm_nonneg LN) (norm_nonneg x)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith

private lemma l2_opNorm_skew_le_sqrt_neg_trace {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : Tᵀ = -T) :
    ‖T‖ ≤ Real.sqrt (-(T * T).trace) := by
  have hω : -(T * T).trace = ∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : T j i = -T i j := by
      have h := congrFun (congrFun hT i) j
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
    rw [hji]
    ring
  have hω_nonneg : 0 ≤ -(T * T).trace := by
    rw [hω]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  let LT : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) T
  have hT_norm : ‖LT‖ = ‖T‖ := (Matrix.l2_opNorm_def T).symm
  rw [← hT_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  set v : EuclideanSpace ℝ (Fin n) := LT x
  have hv_apply : ∀ i : Fin n, v.ofLp i = ∑ j : Fin n, T i j * x.ofLp j := by
    intro i
    change (T *ᵥ x.ofLp) i = _
    simp [Matrix.mulVec, dotProduct]
  have hsq : ‖v‖ ^ 2 ≤ (-(T * T).trace) * ‖x‖ ^ 2 := by
    rw [hω, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      ∑ i : Fin n, (v.ofLp i) ^ 2
          = ∑ i : Fin n, (∑ j : Fin n, T i j * x.ofLp j) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hv_apply i]
      _ ≤ ∑ i : Fin n, (∑ j : Fin n, T i j ^ 2) * (∑ j : Fin n, (x.ofLp j) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun j => T i j) (fun j => x.ofLp j)
      _ = (∑ i : Fin n, ∑ j : Fin n, T i j ^ 2) * (∑ j : Fin n, (x.ofLp j) ^ 2) := by
            rw [← Finset.sum_mul]
  have hsq2 : ‖v‖ ^ 2 ≤ (Real.sqrt (-(T * T).trace) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hω_nonneg]
    exact hsq
  exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  intro n N _htr
  dsimp only
  set S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (N + Nᵀ)
  set T : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (N - Nᵀ)
  constructor
  · have hNT : ‖Nᵀ‖ ≤ ‖N‖ := l2_opNorm_transpose_le N
    have hS : ‖S‖ = |(1 / 2 : ℝ)| * ‖N + Nᵀ‖ := by
      simp only [S, norm_smul, Real.norm_eq_abs]
    have htri : ‖N + Nᵀ‖ ≤ ‖N‖ + ‖Nᵀ‖ := norm_add_le N Nᵀ
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hS, hhalf]
    linarith
  · have hdecomp : N = S + T := by
      ext i j
      simp only [S, T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hTskew : Tᵀ = -T := by
      ext i j
      simp only [T, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      ring
    have hTle : ‖T‖ ≤ Real.sqrt (-(T * T).trace) :=
      l2_opNorm_skew_le_sqrt_neg_trace T hTskew
    calc
      ‖N‖ = ‖S + T‖ := by rw [hdecomp]
      _ ≤ ‖S‖ + ‖T‖ := norm_add_le S T
      _ ≤ ‖S‖ + Real.sqrt (-(T * T).trace) := by linarith

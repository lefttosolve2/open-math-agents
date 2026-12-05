import OMAStatements.S_mo_261275

open WithLp Matrix MeasureTheory ProbabilityTheory OMA.S_mo_261275
open scoped RealInnerProductSpace MatrixOrder

private theorem law_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) (n := ι) A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hpos : (A * Aᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose A
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    change (∫ x, x ∂((stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) (n := ι) A))) = 0
    rw [ContinuousLinearMap.integral_id_map]
    · simp [integral_id_stdGaussian]
    · exact IsGaussian.integrable_id
  · ext x y
    rw [covarianceBilin_map, covarianceBilin_stdGaussian, innerSL_apply_apply,
      covarianceBilin_multivariateGaussian hpos, ← inner_toEuclideanCLM]
    rw [ContinuousLinearMap.adjoint_inner_left]
    have ha : (toEuclideanCLM (𝕜 := ℝ) (n := ι) A).adjoint = toEuclideanCLM (𝕜 := ℝ) (n := ι) Aᵀ := by
      change star (toEuclideanCLM (𝕜 := ℝ) (n := ι) A) = toEuclideanCLM (𝕜 := ℝ) (n := ι) Aᵀ
      rw [← map_star]
      congr 1
    rw [ha, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    exact IsGaussian.memLp_two_id

private theorem mat_bridge (n : ℕ) (μ σ : ℝ) (v : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    bridge n (fun i => μ + σ * v i) k = (bridgeMatrix n σ *ᵥ v) k := by
  let q := ((k.val : ℝ) + 1) / (n + 1 : ℕ)
  have hcard : (∑ i : Fin (n+1), if i ≤ k then (1 : ℝ) else 0) = k.val + 1 := by
    rw [← Finset.sum_filter]
    simp [show Finset.univ.filter (fun i : Fin (n+1) => i ≤ k) = Finset.Iic k by
      ext i; simp]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hq : q * (n + 1 : ℕ) = k.val + 1 := by
    dsimp [q]
    field_simp
  have he (i : Fin (n+1)) :
    (if i ≤ k then μ + σ * v i else 0) =
       (if i ≤ k then (1 : ℝ) else 0) * μ + σ * (if i ≤ k then v i else 0) := by
    by_cases h : i ≤ k <;> simp [h]
  have he' (i : Fin (n+1)) :
      σ * ((if i ≤ k then 1 else 0) - q) * v i =
        σ * (if i ≤ k then v i else 0) - (σ * q) * v i := by
    by_cases h : i ≤ k <;> simp [h] <;> ring
  change (∑ i, if i ≤ k then μ + σ * v i else 0) -
    q * ∑ i, (μ + σ * v i) = ∑ i, σ * ((if i ≤ k then 1 else 0) - q) * v i
  simp_rw [he, he', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination -μ * hq

private theorem orthant {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (a : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1))
      {x | ∀ k, (A *ᵥ x) k ≤ a} =
    multivariateGaussian 0 (A * Aᵀ) {z | ∀ k, z k ≤ a} := by
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ a} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  rw [← law_mul A, Measure.map_apply (by fun_prop) hmeas,
    ← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop)]
  · congr 1
  · exact hmeas.preimage (by fun_prop)

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := by
  intro n μ σ a
  dsimp only
  simp_rw [mat_bridge]
  constructor
  · exact orthant _ a
  · have hset :
        {x | ∀ k, a ≤ (bridgeMatrix n σ *ᵥ x) k} =
          {x | ∀ k, ((-bridgeMatrix n σ) *ᵥ x) k ≤ -a} := by
      ext x
      simp [neg_mulVec, neg_le_neg_iff]
    rw [hset, orthant, transpose_neg, neg_mul_neg]

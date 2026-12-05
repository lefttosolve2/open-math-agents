import OMAStatements.S_mo_261275
import Mathlib

open MeasureTheory ProbabilityTheory Matrix WithLp

theorem OMA.key {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x => toLp 2 (B *ᵥ x)) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (B * Bᵀ) := by
  have hS : (B * Bᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have h1 : (fun x : ι → ℝ => toLp 2 (B *ᵥ x)) = (toEuclideanCLM (𝕜 := ℝ) B) ∘ (toLp 2) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian,
      integral_id_multivariateGaussian, map_zero]
  · refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, inner_toEuclideanCLM,
      covarianceBilin_multivariateGaussian hS, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]

theorem OMA.bridge_eq (n : ℕ) (μ σ : ℝ) (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k =
      (OMA.S_mo_261275.bridgeMatrix n σ *ᵥ x) k := by
  have hc : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h0 : ∑ i : Fin (n+1), (if i ≤ k then μ else 0) = ((k.val : ℝ) + 1) * μ := by
    rw [← Finset.sum_filter]
    simp [Finset.filter_ge_eq_Iic]
  have h1 : ∑ i : Fin (n+1), (if i ≤ k then μ + σ * x i else 0) =
      ((k.val : ℝ) + 1) * μ + σ * ∑ i : Fin (n+1), (if i ≤ k then x i else 0) := by
    rw [← h0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h2 : ∑ i : Fin (n+1), (μ + σ * x i) = ((n + 1 : ℕ) : ℝ) * μ + σ * ∑ i, x i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have h3 : (OMA.S_mo_261275.bridgeMatrix n σ *ᵥ x) k =
      σ * ∑ i : Fin (n+1), (if i ≤ k then x i else 0) -
        σ * (((k.val : ℝ) + 1) / (n + 1 : ℕ)) * ∑ i, x i := by
    simp only [Matrix.mulVec, dotProduct, OMA.S_mo_261275.bridgeMatrix]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h3]
  simp only [OMA.S_mo_261275.bridge]
  rw [h1, h2]
  field_simp
  ring

theorem OMA.meas_set {ι : Type*} [Fintype ι] (a : ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ ι | ∀ k, z k ≤ a} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := by
  intro n μ σ a P A G
  have hf : ∀ B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      Measurable (fun x : Fin (n+1) → ℝ => toLp 2 (B *ᵥ x)) := by
    intro B
    have h1 : (fun x : Fin (n+1) → ℝ => toLp 2 (B *ᵥ x)) =
        (toEuclideanCLM (𝕜 := ℝ) B) ∘ (toLp 2) := rfl
    rw [h1]
    fun_prop
  constructor
  · have hset : {x : Fin (n+1) → ℝ | ∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ a} =
        (fun x : Fin (n+1) → ℝ => toLp 2 (A *ᵥ x)) ⁻¹'
          {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ a} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, OMA.bridge_eq]
      rfl
    rw [hset, ← Measure.map_apply (hf A) (OMA.meas_set a), OMA.key A]
  · have hset : {x : Fin (n+1) → ℝ | ∀ k, a ≤ OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k} =
        (fun x : Fin (n+1) → ℝ => toLp 2 ((-A) *ᵥ x)) ⁻¹'
          {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ -a} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, OMA.bridge_eq, Matrix.neg_mulVec,
        Pi.neg_apply, neg_le_neg_iff]
      rfl
    rw [hset, ← Measure.map_apply (hf (-A)) (OMA.meas_set (-a)), OMA.key (-A)]
    simp [G]

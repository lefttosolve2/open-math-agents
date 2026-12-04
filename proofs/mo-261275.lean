import OMAStatements.S_mo_261275

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder
namespace D7Bridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma matrix_adjoint (A : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) A).adjoint = toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
  change star (toEuclideanCLM (𝕜 := ℝ) A) = toEuclideanCLM (𝕜 := ℝ) Aᵀ
  rw [← map_star]
  congr 1

lemma matrix_gaussian (A : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hPSD : (A * Aᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose A
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map, integral_id_stdGaussian, map_zero,
      integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply, covarianceBilin_multivariateGaussian hPSD,
      ContinuousLinearMap.adjoint_inner_left, matrix_adjoint,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      inner_toEuclideanCLM]

lemma gaussian_neg (S : Matrix ι ι ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun x => -x) =
      multivariateGaussian 0 S := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := -ContinuousLinearMap.id ℝ _
  change (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map L = _
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id]
    simp [L, ContinuousLinearMap.adjoint_id]

lemma prefix_ones (n : ℕ) (k : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if i ≤ k then (1 : ℝ) else 0) = (k.val : ℝ) + 1 := by
  classical
  have hs : Finset.univ.filter (fun i : Fin (n + 1) => i ≤ k) = Finset.Iic k := by
    ext i
    simp
  rw [← Finset.sum_filter, hs]
  simp


lemma matrix_pi_gaussian (A : Matrix ι ι ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        (fun x : ι → ℝ => toLp 2 (A *ᵥ x)) = multivariateGaussian 0 (A * Aᵀ) := by
  rw [← matrix_gaussian A, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma bridge_affine (n : ℕ) (μ σ : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k =
      (OMA.S_mo_261275.bridgeMatrix n σ *ᵥ x) k := by
  classical
  let r : ℝ := ((k.val : ℝ) + 1) / (n + 1 : ℕ)
  change (∑ i : Fin (n + 1), if i ≤ k then μ + σ * x i else 0) - r * (Finset.univ.sum (fun i : Fin (n + 1) => μ + σ * x i)) =
    ∑ i : Fin (n + 1), σ * ((if i ≤ k then 1 else 0) - r) * x i
  have ha : (∑ i : Fin (n + 1), if i ≤ k then μ + σ * x i else 0) =
      μ * ((k.val : ℝ) + 1) + σ * ∑ i : Fin (n + 1), if i ≤ k then x i else 0 := by
    calc
      _ = ∑ i : Fin (n + 1), (μ * (if i ≤ k then 1 else 0) + σ * (if i ≤ k then x i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, prefix_ones]
  have hb : (Finset.univ.sum (fun i : Fin (n + 1) => μ + σ * x i)) =
      ((n : ℝ) + 1) * μ + σ * ∑ i : Fin (n + 1), x i := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : (∑ i : Fin (n + 1), σ * ((if i ≤ k then 1 else 0) - r) * x i) =
      σ * (∑ i : Fin (n + 1), if i ≤ k then x i else 0) - (σ * r) * ∑ i : Fin (n + 1), x i := by
    calc
      _ = ∑ i : Fin (n + 1), (σ * (if i ≤ k then x i else 0) - (σ * r) * x i) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [ha, hb, hc]
  dsimp only [r]
  push_cast
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity] <;> ring

theorem whole : type_of% @OMA.S_mo_261275.main := by
  intro n μ σ a
  dsimp only
  let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
  let A := OMA.S_mo_261275.bridgeMatrix n σ
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + 1))) (A * Aᵀ)
  have hLaw : P.map (fun x => toLp 2 (A *ᵥ x)) = G := matrix_pi_gaussian A
  have hupper (b : ℝ) :
      P {x | ∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ b} =
        G {z | ∀ k, z k ≤ b} := by
    rw [← hLaw, Measure.map_apply (by fun_prop) (by measurability)]
    congr 1
    ext x
    change (∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ b) ↔
      ∀ k, (A *ᵥ x) k ≤ b
    simp only [bridge_affine, A]
  have hlower :
      P {x | ∀ k, a ≤ OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k} =
        G {z | ∀ k, a ≤ z k} := by
    rw [← hLaw, Measure.map_apply (by fun_prop) (by measurability)]
    congr 1
    ext x
    change (∀ k, a ≤ OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k) ↔
      ∀ k, a ≤ (A *ᵥ x) k
    simp only [bridge_affine, A]
  constructor
  · exact hupper a
  · rw [hlower]
    have hneg : G.map (fun z => -z) = G := gaussian_neg (A * Aᵀ)
    have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, z k ≤ -a} := by
      measurability
    have he : (fun z : EuclideanSpace ℝ (Fin (n + 1)) => -z) ⁻¹'
        {z | ∀ k, z k ≤ -a} = {z | ∀ k, a ≤ z k} := by
      ext z
      simp
    have hmap := Measure.map_apply (μ := G) measurable_neg hm
    rw [hneg, he] at hmap
    exact hmap.symm

end D7Bridge

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := D7Bridge.whole

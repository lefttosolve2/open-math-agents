import OMAStatements.S_mo_261275

namespace OMA.P_mo_261275

open OMA.S_mo_261275
open Matrix MeasureTheory ProbabilityTheory Complex

private lemma bridge_eq_mulVec (n : ℕ) (μ σ : ℝ) (x : Fin (n + 1) → ℝ) :
    bridge n (fun i => μ + σ * x i) = bridgeMatrix n σ *ᵥ x := by
  ext k
  simp only [bridge, bridgeMatrix, Matrix.mulVec, dotProduct]
  have h1 : (∑ i : Fin (n + 1), if i ≤ k then μ + σ * x i else 0) =
      ((k.val : ℝ) + 1) * μ + σ * ∑ i : Fin (n + 1), if i ≤ k then x i else 0 := by
    have hsplit : (∑ i : Fin (n + 1), if i ≤ k then μ + σ * x i else 0) =
        (∑ i : Fin (n + 1), if i ≤ k then μ else 0) +
        σ * (∑ i : Fin (n + 1), if i ≤ k then x i else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => i ≤ k)).card = k.val + 1 := by
      have hbi : (Finset.univ.filter (fun i : Fin (n + 1) => i ≤ k)) = Finset.Iic k := by
        ext i; simp
      rw [hbi, Fin.card_Iic]
    rw [hcard]
    push_cast
    ring
  have h2 : ∑ i : Fin (n + 1), (μ + σ * x i) = ((n + 1 : ℕ) : ℝ) * μ + σ * ∑ i : Fin (n + 1), x i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [h1, h2]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * μ + σ * ∑ i, x i) =
      ((k.val : ℝ) + 1) * μ + σ * (((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) * ∑ i, x i) := by
    field_simp [hne]
  rw [hcancel]
  have h3 : (∑ i : Fin (n + 1),
      σ * ((if i ≤ k then (1 : ℝ) else 0) - ((k.val : ℝ) + 1) / (n + 1 : ℕ)) * x i) =
      σ * (∑ i : Fin (n + 1), if i ≤ k then x i else 0) -
      σ * (((k.val : ℝ) + 1) / (n + 1 : ℕ) * ∑ i : Fin (n + 1), x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h3]
  ring

private lemma map_stdGaussian_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) B) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (B * Bᵀ) := by
  have hpsd : (B * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
  ext t
  rw [charFun_multivariateGaussian hpsd]
  have hL : charFun ((stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) B)) t =
      charFun (stdGaussian (EuclideanSpace ℝ ι))
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint t) := by
    rw [charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    rw [ContinuousLinearMap.adjoint_inner_right]
  rw [hL, charFun_stdGaussian]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hnorm : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint t‖ ^ 2 = t ⬝ᵥ (B * Bᵀ) *ᵥ t := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm x (Matrix.toEuclideanCLM (𝕜 := ℝ) B y),
        inner_toEuclideanCLM, inner_toEuclideanCLM]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hadj]
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) B (Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ t) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B * Bᵀ) t := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    rw [hcomp, real_inner_comm, inner_toEuclideanCLM]
  rw [← Complex.ofReal_pow, hnorm]
  push_cast
  ring

theorem solution :
    ∀ (n : ℕ) (μ σ a : ℝ),
      let P := Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
      let A := bridgeMatrix n σ
      let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) (A * Aᵀ)
      P {x | ∀ k, bridge n (fun i => μ + σ * x i) k ≤ a} =
        G {z | ∀ k, z k ≤ a} ∧
      P {x | ∀ k, a ≤ bridge n (fun i => μ + σ * x i) k} =
        G {z | ∀ k, z k ≤ -a} := by
  intro n μ σ a
  dsimp only
  let P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
  let A := bridgeMatrix n σ
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + 1))) (A * Aᵀ)
  have hmap_pos : P.map ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∘ (WithLp.toLp 2)) = G := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      map_stdGaussian_toEuclideanCLM]
  have hmap_neg : P.map ((Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)) ∘ (WithLp.toLp 2)) = G := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      map_stdGaussian_toEuclideanCLM]
    simp [G]
  have hmeas_set : ∀ c : ℝ, MeasurableSet ({z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, z k ≤ c}) := by
    intro c
    have heq : {z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, z k ≤ c} =
        ⋂ k : Fin (n + 1), {z : EuclideanSpace ℝ (Fin (n + 1)) | z k ≤ c} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      isClosed_le (PiLp.continuous_apply 2 _ k) continuous_const |>.measurableSet
  have hclm_eval : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
      (k : Fin (n + 1)),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)) k = (M *ᵥ x) k := by
    intro M x k
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)) k =
        inner ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)) := by
      simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
    rw [h1, inner_toEuclideanCLM]
    simp [EuclideanSpace.basisFun_apply]
  constructor
  · change P {x | ∀ k, bridge n (fun i => μ + σ * x i) k ≤ a} = G {z | ∀ k, z k ≤ a}
    rw [← hmap_pos, Measure.map_apply (by fun_prop) (hmeas_set a)]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, bridge_eq_mulVec,
      hclm_eval]
    rfl
  · change P {x | ∀ k, a ≤ bridge n (fun i => μ + σ * x i) k} = G {z | ∀ k, z k ≤ -a}
    rw [← hmap_neg, Measure.map_apply (by fun_prop) (hmeas_set (-a))]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, bridge_eq_mulVec,
      hclm_eval, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
    rfl

end OMA.P_mo_261275

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := OMA.P_mo_261275.solution

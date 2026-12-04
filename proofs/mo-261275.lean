import OMAStatements.S_mo_261275

namespace OMA.X_mo_261275

open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_261275

theorem bridge_eq (n : ℕ) (μ σ : ℝ) (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    bridge n (fun i => μ + σ * x i) k = (bridgeMatrix n σ *ᵥ x) k := by
  have hcard : (∑ i : Fin (n+1), if i ≤ k then (1 : ℝ) else 0) = (k.val : ℝ) + 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun i : Fin (n+1) => i ≤ k) = Finset.Iic k := by
      ext i; simp
    rw [this, Fin.card_Iic]
    push_cast; ring
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [bridge, bridgeMatrix, mulVec, dotProduct]
  have e1 : (∑ i : Fin (n+1), if i ≤ k then μ + σ * x i else 0)
      = μ * (∑ i : Fin (n+1), if i ≤ k then (1 : ℝ) else 0)
        + ∑ i : Fin (n+1), (if i ≤ k then (1 : ℝ) else 0) * (σ * x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have e2 : (∑ i : Fin (n+1), (μ + σ * x i)) = ((n + 1 : ℕ) : ℝ) * μ + σ * ∑ i, x i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
  rw [e1, e2, hcard]
  have e3 : (∑ i : Fin (n+1), σ * ((if i ≤ k then (1 : ℝ) else 0) - ((k.val : ℝ) + 1) / (n + 1 : ℕ)) * x i)
      = ∑ i : Fin (n+1), (if i ≤ k then (1 : ℝ) else 0) * (σ * x i)
        - ((k.val : ℝ) + 1) / (n + 1 : ℕ) * (σ * ∑ i, x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e3]
  generalize (∑ i : Fin (n+1), (if i ≤ k then (1:ℝ) else 0) * (σ * x i)) = S
  generalize (∑ i, x i) = T
  field_simp
  ring

theorem map_eq (n : ℕ) (σ : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)).map
        (fun x => WithLp.toLp 2 (bridgeMatrix n σ *ᵥ x) : (Fin (n+1) → ℝ) → EuclideanSpace ℝ (Fin (n+1)))
      = multivariateGaussian 0 (bridgeMatrix n σ * (bridgeMatrix n σ)ᵀ) := by
  set A := bridgeMatrix n σ
  have hf : (fun x => WithLp.toLp 2 (A *ᵥ x) : (Fin (n+1) → ℝ) → EuclideanSpace ℝ (Fin (n+1)))
      = (toEuclideanCLM (𝕜 := ℝ) A) ∘ (WithLp.toLp 2) := by
    funext x; simp
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  have hS : (A * Aᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose A
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian hS, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have key : ∀ x : EuclideanSpace ℝ (Fin (n+1)),
      inner ℝ (toEuclideanCLM (𝕜 := ℝ) A x) t = inner ℝ x (WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp t)) := by
    intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, star_trivial]
    rw [dotProduct_mulVec, mulVec_transpose]
  simp_rw [key]
  rw [← charFun_apply, charFun_stdGaussian]
  congr 1
  have hn : ‖(WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp t) : EuclideanSpace ℝ (Fin (n+1)))‖ ^ 2
      = WithLp.ofLp t ⬝ᵥ (A * Aᵀ) *ᵥ WithLp.ofLp t := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Complex.ofReal_pow, hn]
  push_cast
  ring

theorem X_main :
    ∀ (n : ℕ) (μ σ a : ℝ),
      let P := Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
      let A := bridgeMatrix n σ
      let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) (A * Aᵀ)
      P {x | ∀ k, bridge n (fun i => μ + σ * x i) k ≤ a} =
        G {z | ∀ k, z k ≤ a} ∧
      P {x | ∀ k, a ≤ bridge n (fun i => μ + σ * x i) k} =
        G {z | ∀ k, z k ≤ -a} := by
  intro n μ σ a P A G
  have hmeasS : ∀ b : ℝ, MeasurableSet {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ b} := by
    intro b
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  have hψ : Measurable (fun x => WithLp.toLp 2 (A *ᵥ x) : (Fin (n+1) → ℝ) → EuclideanSpace ℝ (Fin (n+1))) := by
    fun_prop
  have part1 : ∀ b : ℝ, P {x | ∀ k, (A *ᵥ x) k ≤ b} = G {z | ∀ k, z k ≤ b} := by
    intro b
    simp only [G, A, ← map_eq n σ]
    rw [Measure.map_apply hψ (hmeasS b)]
    rfl
  have hneg : P.map (fun x => -x) = P := by
    simp only [P]
    have : (fun x : Fin (n+1) → ℝ => -x) = fun x i => (fun y : ℝ => -y) (x i) := rfl
    rw [this, Measure.pi_map_pi (fun _ => by fun_prop)]
    simp [gaussianReal_map_neg]
  constructor
  · simp only [bridge_eq]
    exact part1 a
  · simp only [bridge_eq]
    have hmeasP : MeasurableSet {x : Fin (n+1) → ℝ | ∀ k, (A *ᵥ x) k ≤ -a} := hψ (hmeasS (-a))
    have hset : {x : Fin (n+1) → ℝ | ∀ k, a ≤ (A *ᵥ x) k}
        = (fun x => -x) ⁻¹' {x | ∀ k, (A *ᵥ x) k ≤ -a} := by
      ext x
      show (∀ k, a ≤ (A *ᵥ x) k) ↔ ∀ k, (A *ᵥ (-x)) k ≤ -a
      simp only [mulVec_neg, Pi.neg_apply, neg_le_neg_iff]
    show P {x | ∀ k, a ≤ (A *ᵥ x) k} = _
    rw [hset, ← Measure.map_apply (by fun_prop) hmeasP, hneg, part1]

end OMA.X_mo_261275

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := OMA.X_mo_261275.X_main

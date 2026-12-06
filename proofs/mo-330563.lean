import OMAStatements.S_mo_330563

open Filter
open scoped Topology

namespace OMAH

section Hadamard
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem radius_curry (p : FormalMultilinearSeries 𝕜 E F) (v : E) :
    p.radius ≤ FormalMultilinearSeries.radius (fun m => (p (m+1)).curryLeft v : FormalMultilinearSeries 𝕜 E F) := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  refine FormalMultilinearSeries.le_radius_of_bound _ (C * ‖v‖ / r) fun m => ?_
  have hrpos : (0:ℝ) < r := by positivity
  have h1 : ‖(p (m+1)).curryLeft v‖ ≤ ‖p (m+1)‖ * ‖v‖ := by
    have := ((p (m+1)).curryLeft).le_opNorm v
    rwa [ContinuousMultilinearMap.curryLeft_norm] at this
  rw [le_div_iff₀ hrpos]
  calc ‖(p (m+1)).curryLeft v‖ * (r:ℝ) ^ m * r ≤ ‖p (m+1)‖ * ‖v‖ * (r:ℝ)^m * r := by gcongr
    _ = (‖p (m+1)‖ * (r:ℝ)^(m+1)) * ‖v‖ := by ring
    _ ≤ C * ‖v‖ := by gcongr; exact hC _

theorem hadamard [CompleteSpace F] {ι : Type*} [Fintype ι] (ℓ : ι → E →L[𝕜] 𝕜) (e : ι → E)
    (he : ∀ x, ∑ i, ℓ i x • e i = x) {u : E → F} (hu : AnalyticAt 𝕜 u 0) :
    ∃ g : ι → E → F, (∀ i, AnalyticAt 𝕜 (g i) 0) ∧
      ∀ᶠ x in 𝓝 0, u x = u 0 + ∑ i, ℓ i x • g i x := by
  obtain ⟨p, r, hp⟩ := hu
  let q : ι → FormalMultilinearSeries 𝕜 E F := fun i m => (p (m+1)).curryLeft (e i)
  have hrad : ∀ i, p.radius ≤ (q i).radius := fun i => radius_curry p (e i)
  have hqpos : ∀ i, 0 < (q i).radius := fun i => lt_of_lt_of_le (hp.r_pos.trans_le hp.r_le) (hrad i)
  refine ⟨fun i => (q i).sum, fun i => ((q i).hasFPowerSeriesOnBall (hqpos i)).analyticAt, ?_⟩
  have hball : Metric.eball (0:E) r ∈ 𝓝 0 := Metric.eball_mem_nhds _ hp.r_pos
  filter_upwards [hball] with x hx
  have h1 := hp.hasSum hx
  simp only [zero_add] at h1
  have h2 : ∀ i, HasSum (fun m => q i m (fun _ => x)) ((q i).sum x) := by
    intro i
    have := ((q i).hasFPowerSeriesOnBall (hqpos i)).hasSum
      (y := x) (Metric.eball_subset_eball (hp.r_le.trans (hrad i)) hx)
    simpa using this
  have h3 : HasSum (fun m => ∑ i, ℓ i x • q i m (fun _ => x)) (∑ i, ℓ i x • (q i).sum x) :=
    hasSum_sum fun i _ => (h2 i).const_smul _
  have key : ∀ m, (∑ i, ℓ i x • q i m (fun _ => x)) = p (m+1) (fun _ => x) := by
    intro m
    have hc : (p (m+1)) (fun _ => x) = (p (m+1)).curryLeft x (fun _ => x) := by
      rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 1
      ext j
      refine Fin.cases ?_ ?_ j <;> simp
    have hs : (p (m+1)).curryLeft x = ∑ i, ℓ i x • (p (m+1)).curryLeft (e i) := by
      conv_lhs => rw [← he x]
      simp [map_sum, map_smul]
    rw [hc, hs]
    simp [q]
  simp only [key] at h3
  have h4 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.range_one, Finset.sum_singleton] at h4
  have h5 := h4.unique h3
  have h0 : p 0 (fun _ => x) = u 0 := by
    have := hp.coeff_zero (fun _ => x)
    simpa using this
  rw [h0] at h5
  rw [← h5]; abel

end Hadamard


section Model
open MvPolynomial
variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R]

theorem model_approx (ev : MvPolynomial ι k →ₐ[k] R)
    (ha : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ (idealOfVars ι k).map ev) :
    ∀ N (r : R), ∃ p, r - ev p ∈ ((idealOfVars ι k).map ev) ^ N := by
  set M := (idealOfVars ι k).map ev with hM
  intro N
  induction N with
  | zero => intro r; exact ⟨0, by simp⟩
  | succ N ih =>
    intro r
    obtain ⟨p, hp⟩ := ih r
    have key : ∀ x ∈ M ^ N, ∃ q, x - ev q ∈ M ^ (N+1) := by
      intro x hx
      rw [hM, ← Ideal.map_pow, Ideal.map] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨q, -, rfl⟩ := hy
        exact ⟨q, by simp⟩
      | zero => exact ⟨0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨q1, h1⟩ := hy
        obtain ⟨q2, h2⟩ := hz
        refine ⟨q1 + q2, ?_⟩
        have := add_mem h1 h2
        rw [map_add]; convert this using 1; ring
      | smul a y hy ih2 =>
        obtain ⟨q, hq⟩ := ih2
        obtain ⟨c, hc⟩ := ha a
        refine ⟨c • q, ?_⟩
        have hy' : y ∈ M ^ N := by
          rw [hM, ← Ideal.map_pow]; exact hy
        have h1 : (a - algebraMap k R c) * y ∈ M ^ (N+1) := by
          rw [pow_succ']; exact Ideal.mul_mem_mul hc hy'
        have h2 : algebraMap k R c * (y - ev q) ∈ M ^ (N+1) := Ideal.mul_mem_left _ _ hq
        have := add_mem h1 h2
        rw [map_smul, smul_eq_mul, Algebra.smul_def]
        convert this using 1; ring
    obtain ⟨q, hq⟩ := key _ hp
    exact ⟨p + q, by rw [map_add]; convert hq using 1; ring⟩

theorem model_comap (ev : MvPolynomial ι k →ₐ[k] R)
    (ha : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ (idealOfVars ι k).map ev)
    (hb : ∀ N p, ev p ∈ ((idealOfVars ι k).map ev) ^ N → p ∈ idealOfVars ι k ^ N)
    {N : ℕ} (S : Set R) (hJ : ((idealOfVars ι k).map ev) ^ N ≤ Ideal.span S)
    (t : R → MvPolynomial ι k) (ht : ∀ s ∈ S, s - ev (t s) ∈ ((idealOfVars ι k).map ev) ^ N) :
    (Ideal.span S).comap ev = Ideal.span (t '' S) ⊔ idealOfVars ι k ^ N := by
  set M := (idealOfVars ι k).map ev with hM
  apply le_antisymm
  · intro p hp
    have key : ∀ x ∈ Ideal.span S, ∃ q ∈ Ideal.span (t '' S), x - ev q ∈ M ^ N := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact ⟨t y, Ideal.subset_span ⟨y, hy, rfl⟩, ht y hy⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨q1, hq1, h1⟩ := hy
        obtain ⟨q2, hq2, h2⟩ := hz
        refine ⟨q1 + q2, add_mem hq1 hq2, ?_⟩
        have := add_mem h1 h2
        rw [map_add]; convert this using 1; ring
      | smul a y hy ih2 =>
        obtain ⟨q, hq, h⟩ := ih2
        obtain ⟨b, hb⟩ := model_approx ev ha N a
        refine ⟨b * q, Ideal.mul_mem_left _ _ hq, ?_⟩
        have hyN : y ∈ M ^ N ⊔ Ideal.span S := le_sup_right (a := M ^ N) hy
        have h1 : (a - ev b) * y ∈ M ^ N := Ideal.mul_mem_right _ _ hb
        have h2 : ev b * (y - ev q) ∈ M ^ N := Ideal.mul_mem_left _ _ h
        have := add_mem h1 h2
        rw [map_mul, smul_eq_mul]
        convert this using 1; ring
    obtain ⟨q, hq, h⟩ := key _ hp
    have hpq : p - q ∈ idealOfVars ι k ^ N := hb N _ (by rw [map_sub]; exact h)
    have : p = q + (p - q) := by ring
    rw [this]
    exact add_mem (Ideal.mem_sup_left hq) (Ideal.mem_sup_right hpq)
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      show ev (t s) ∈ Ideal.span S
      have h1 : s ∈ Ideal.span S := Ideal.subset_span hs
      have h2 := hJ (ht s hs)
      have := sub_mem h1 h2
      simpa using this
    · intro p hp
      show ev p ∈ Ideal.span S
      apply hJ
      rw [hM, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hp

theorem model_surj (ev : MvPolynomial ι k →ₐ[k] R)
    (ha : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ (idealOfVars ι k).map ev)
    {N : ℕ} (J : Ideal R) (hJ : ((idealOfVars ι k).map ev) ^ N ≤ J) :
    Function.Surjective ((Ideal.Quotient.mkₐ k J).comp ev) := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hp⟩ := model_approx ev ha N r
  refine ⟨p, ?_⟩
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq]
  have := J.neg_mem (hJ hp)
  simpa using this

noncomputable def model_equiv (ev : MvPolynomial ι k →ₐ[k] R)
    (ha : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ (idealOfVars ι k).map ev)
    {N : ℕ} (J : Ideal R) (hJ : ((idealOfVars ι k).map ev) ^ N ≤ J) :
    (MvPolynomial ι k ⧸ J.comap ev) ≃ₐ[k] R ⧸ J :=
  (Ideal.quotientEquivAlgOfEq k (by
      ext p; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem])).trans
    (Ideal.quotientKerAlgEquivOfSurjective (model_surj ev ha J hJ))

end Model


section Tensor
open MvPolynomial TensorProduct
variable {k σ τ : Type*} [Field k]

variable (k σ τ) in
noncomputable def sumTensorEquiv :
    (MvPolynomial σ k ⊗[k] MvPolynomial τ k) ≃ₐ[k] MvPolynomial (σ ⊕ τ) k :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.productMap (rename Sum.inl) (rename Sum.inr))
    (aeval (Sum.elim (fun i => X i ⊗ₜ 1) (fun j => 1 ⊗ₜ X j)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp [Algebra.TensorProduct.productMap_apply_tmul])
    (by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext; intro i; simp
      · apply MvPolynomial.algHom_ext; intro i; simp)

theorem sumTensorEquiv_tmul (a : MvPolynomial σ k) (b : MvPolynomial τ k) :
    sumTensorEquiv k σ τ (a ⊗ₜ b) = rename Sum.inl a * rename Sum.inr b := by
  simp [sumTensorEquiv, Algebra.TensorProduct.productMap_apply_tmul]

theorem restrictScalars_map_algEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (e : A ≃ₐ[k] B) (J : Ideal A) :
    (J.restrictScalars k).map (e.toLinearEquiv : A →ₗ[k] B) = (J.map e).restrictScalars k := by
  ext y
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
  have : J.map e = J.map (e.toRingEquiv : A →+* B) := rfl
  rw [this, Ideal.map_comap_of_equiv, Ideal.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨e.symm y, hy, by simp⟩

theorem finrank_sum_quot (I1 : Ideal (MvPolynomial σ k)) (I2 : Ideal (MvPolynomial τ k)) :
    Module.finrank k (MvPolynomial (σ ⊕ τ) k ⧸ (I1.map (rename Sum.inl) ⊔ I2.map (rename Sum.inr))) =
      Module.finrank k (MvPolynomial σ k ⧸ I1) * Module.finrank k (MvPolynomial τ k ⧸ I2) := by
  set m := I1.restrictScalars k
  set n := I2.restrictScalars k
  have e1 := TensorProduct.quotientTensorQuotientEquiv m n
  have hK : (LinearMap.range (TensorProduct.map m.subtype (LinearMap.id : MvPolynomial τ k →ₗ[k] _)) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id : MvPolynomial σ k →ₗ[k] _) n.subtype)).map
        ((sumTensorEquiv k σ τ).toLinearEquiv : _ →ₗ[k] MvPolynomial (σ ⊕ τ) k) =
      (I1.map (rename Sum.inl) ⊔ I2.map (rename Sum.inr)).restrictScalars k := by
    have h1 := Ideal.map_includeLeft_eq (R := k) (B := MvPolynomial τ k) I1
    have h2 := Ideal.map_includeRight_eq (R := k) (A := MvPolynomial σ k) I2
    rw [LinearMap.rTensor] at h1
    rw [LinearMap.lTensor] at h2
    have hl : Ideal.map (sumTensorEquiv k σ τ)
        (Ideal.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)) I1) = Ideal.map (rename (R := k) Sum.inl) I1 := by
      have := (Ideal.map_map (I := I1)
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)).toRingHom
        (sumTensorEquiv k σ τ).toRingEquiv.toRingHom)
      refine this.trans ?_
      congr 1
      apply congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext (fun i => ?_)
        (f := (sumTensorEquiv k σ τ).toAlgHom.comp Algebra.TensorProduct.includeLeft))
      simp [sumTensorEquiv]
    have hr : Ideal.map (sumTensorEquiv k σ τ)
        (Ideal.map (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)) I2) = Ideal.map (rename (R := k) Sum.inr) I2 := by
      have := (Ideal.map_map (I := I2)
        (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)).toRingHom
        (sumTensorEquiv k σ τ).toRingEquiv.toRingHom)
      refine this.trans ?_
      congr 1
      apply congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext (fun i => ?_)
        (f := (sumTensorEquiv k σ τ).toAlgHom.comp Algebra.TensorProduct.includeRight))
      simp [sumTensorEquiv]
    rw [← h1, ← h2, ← Submodule.restrictScalars_sup, restrictScalars_map_algEquiv,
      Ideal.map_sup, hl, hr]
  have e2 := Submodule.Quotient.equiv _ _ (sumTensorEquiv k σ τ).toLinearEquiv hK
  have e3 := Submodule.Quotient.restrictScalarsEquiv k (I1.map (rename Sum.inl) ⊔ I2.map (rename (R := k) Sum.inr))
  rw [← e3.finrank_eq, ← e2.finrank_eq, ← e1.finrank_eq, Module.finrank_tensorProduct,
    (Submodule.Quotient.restrictScalarsEquiv k I1).finrank_eq,
    (Submodule.Quotient.restrictScalarsEquiv k I2).finrank_eq]

theorem finite_sum_quot (I1 : Ideal (MvPolynomial σ k)) (I2 : Ideal (MvPolynomial τ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I1)] [Module.Finite k (MvPolynomial τ k ⧸ I2)] :
    Module.Finite k (MvPolynomial (σ ⊕ τ) k ⧸ (I1.map (rename Sum.inl) ⊔ I2.map (rename Sum.inr))) := by
  set m := I1.restrictScalars k
  set n := I2.restrictScalars k
  have e1 := TensorProduct.quotientTensorQuotientEquiv m n
  have hK : (LinearMap.range (TensorProduct.map m.subtype (LinearMap.id : MvPolynomial τ k →ₗ[k] _)) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id : MvPolynomial σ k →ₗ[k] _) n.subtype)).map
        ((sumTensorEquiv k σ τ).toLinearEquiv : _ →ₗ[k] MvPolynomial (σ ⊕ τ) k) =
      (I1.map (rename Sum.inl) ⊔ I2.map (rename Sum.inr)).restrictScalars k := by
    have h1 := Ideal.map_includeLeft_eq (R := k) (B := MvPolynomial τ k) I1
    have h2 := Ideal.map_includeRight_eq (R := k) (A := MvPolynomial σ k) I2
    rw [LinearMap.rTensor] at h1
    rw [LinearMap.lTensor] at h2
    have hl : Ideal.map (sumTensorEquiv k σ τ)
        (Ideal.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)) I1) = Ideal.map (rename (R := k) Sum.inl) I1 := by
      have := (Ideal.map_map (I := I1)
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)).toRingHom
        (sumTensorEquiv k σ τ).toRingEquiv.toRingHom)
      refine this.trans ?_
      congr 1
      apply congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext (fun i => ?_)
        (f := (sumTensorEquiv k σ τ).toAlgHom.comp Algebra.TensorProduct.includeLeft))
      simp [sumTensorEquiv]
    have hr : Ideal.map (sumTensorEquiv k σ τ)
        (Ideal.map (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)) I2) = Ideal.map (rename (R := k) Sum.inr) I2 := by
      have := (Ideal.map_map (I := I2)
        (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial σ k)
          (B := MvPolynomial τ k)).toRingHom
        (sumTensorEquiv k σ τ).toRingEquiv.toRingHom)
      refine this.trans ?_
      congr 1
      apply congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext (fun i => ?_)
        (f := (sumTensorEquiv k σ τ).toAlgHom.comp Algebra.TensorProduct.includeRight))
      simp [sumTensorEquiv]
    rw [← h1, ← h2, ← Submodule.restrictScalars_sup, restrictScalars_map_algEquiv,
      Ideal.map_sup, hl, hr]
  have e2 := Submodule.Quotient.equiv _ _ (sumTensorEquiv k σ τ).toLinearEquiv hK
  have e3 := Submodule.Quotient.restrictScalarsEquiv k (I1.map (rename Sum.inl) ⊔ I2.map (rename (R := k) Sum.inr))
  have : Module.Finite k (MvPolynomial σ k ⧸ m) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I1).symm
  have : Module.Finite k (MvPolynomial τ k ⧸ n) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I2).symm
  exact Module.Finite.equiv (e1.trans (e2.trans e3))

end Tensor


section Conj
open MvPolynomial

noncomputable def cjE (ι : Type*) : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  MvPolynomial.mapEquiv ι (starRingAut : ℂ ≃+* ℂ)

theorem finrank_conj_quot {ι : Type*} (I : Ideal (MvPolynomial ι ℂ)) :
    Module.finrank ℂ (MvPolynomial ι ℂ ⧸ I) =
      Module.finrank ℂ (MvPolynomial ι ℂ ⧸ I.map (cjE ι : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ)) := by
  apply Algebra.finrank_eq_of_equiv_equiv (starRingAut : ℂ ≃+* ℂ)
    (Ideal.quotientEquiv I (I.map (cjE ι : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ)) (cjE ι) rfl)
  ext c
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, Ideal.quotientEquiv_mk]
  congr 1
  simp [cjE, MvPolynomial.algebraMap_eq]

end Conj


section Growth
open MvPolynomial Asymptotics

theorem eval_smul_hom {σ R : Type*} [CommRing R] {φ : MvPolynomial σ R} {d : ℕ}
    (hφ : φ.IsHomogeneous d) (t : R) (v : σ → R) :
    eval (fun i => t * v i) φ = t ^ d * eval v φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, Finset.mul_sum, eval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hφ.degree_eq_sum_deg_support hs]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem poly_coeff_zero_of_isBigO : ∀ (N : ℕ) (P : Polynomial ℂ),
    (fun t : ℝ => P.eval (t : ℂ)) =O[𝓝[≠] 0] (fun t : ℝ => t ^ N) → ∀ d < N, P.coeff d = 0 := by
  intro N
  induction N with
  | zero => intro P _ d hd; omega
  | succ N ih =>
    intro P hP
    have h0 : P.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have ht : Filter.Tendsto (fun t : ℝ => P.eval (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
        apply hP.trans_tendsto
        have : Filter.Tendsto (fun t : ℝ => t ^ (N+1)) (𝓝 0) (𝓝 0) := by
          have := ((continuous_pow (N+1)).tendsto (0:ℝ))
          simpa using this
        exact this.mono_left nhdsWithin_le_nhds
      have hc : Filter.Tendsto (fun t : ℝ => P.eval (t : ℂ)) (𝓝[≠] 0) (𝓝 (P.eval ((0:ℝ):ℂ))) := by
        have : Continuous (fun t : ℝ => P.eval (t : ℂ)) :=
          (Polynomial.continuous P).comp Complex.continuous_ofReal
        exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique hc ht
      simpa using this
    obtain ⟨Q, hQ⟩ : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
    have hQO : (fun t : ℝ => Q.eval (t : ℂ)) =O[𝓝[≠] 0] (fun t : ℝ => t ^ N) := by
      obtain ⟨C, hC⟩ := hP.bound
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, self_mem_nhdsWithin] with t h1 h2
      rw [hQ] at h1
      simp only [Polynomial.eval_mul, Polynomial.eval_X, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs] at h1 ⊢
      have htpos : 0 < |t| := abs_pos.mpr h2
      rw [pow_succ] at h1
      have : |t| * ‖Q.eval (t:ℂ)‖ ≤ |t| * (C * |t| ^ N) := by linarith
      exact le_of_mul_le_mul_left this htpos
    intro d hd
    rcases d with _ | d
    · exact h0
    · rw [hQ, Polynomial.coeff_X_mul]
      exact ih Q hQO d (by omega)

theorem hom_eval_zero_of_isBigO {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : ι → E → ℂ) (hℓ : ∀ i (t : ℝ) x, ℓ i (t • x) = t * ℓ i x)
    (p : MvPolynomial ι ℂ) (N : ℕ)
    (h : (fun x => eval (fun i => ℓ i x) p) =O[𝓝 0] (fun x => ‖x‖ ^ N)) :
    ∀ d < N, ∀ x, eval (fun i => ℓ i x) (homogeneousComponent d p) = 0 := by
  intro d hd x
  set D := p.totalDegree + 1
  let P : Polynomial ℂ := ∑ j ∈ Finset.range D,
    Polynomial.C (eval (fun i => ℓ i x) (homogeneousComponent j p)) * Polynomial.X ^ j
  have hPeval : ∀ t : ℝ, P.eval (t : ℂ) = eval (fun i => ℓ i (t • x)) p := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, hℓ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_smul_hom (homogeneousComponent_isHomogeneous j p)]
    ring
  have hO : (fun t : ℝ => P.eval (t : ℂ)) =O[𝓝[≠] 0] (fun t : ℝ => t ^ N) := by
    simp only [hPeval]
    have ht : Filter.Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
      have : Filter.Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0:ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := h.comp_tendsto ht
    refine h2.trans ?_
    refine IsBigO.of_bound (‖x‖ ^ N) (Filter.Eventually.of_forall fun t => ?_)
    simp [norm_smul, mul_pow, mul_comm]
  have hc := poly_coeff_zero_of_isBigO N P hO d hd
  by_cases hdD : d < D
  · have : P.coeff d = eval (fun i => ℓ i x) (homogeneousComponent d p) := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h'; exact absurd (Finset.mem_range.mpr hdD) h'
    rw [← this, hc]
  · rw [homogeneousComponent_eq_zero d p (by omega)]
    simp

end Growth


section GermPoly
open MvPolynomial Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}

theorem ev_val (S : Subalgebra ℂ (Germ (𝓝 (0:E)) ℂ)) (ℓ : ι → E → ℂ)
    (hℓ : ∀ i, (Germ.ofFun (ℓ i) : Germ (𝓝 (0:E)) ℂ) ∈ S) (p : MvPolynomial ι ℂ) :
    ((aeval (fun i => (⟨Germ.ofFun (ℓ i), hℓ i⟩ : S)) p : S) : Germ (𝓝 (0:E)) ℂ) =
      Germ.ofFun (fun x => eval (fun i => ℓ i x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, Subalgebra.coe_mul, hp, aeval_X, eval_mul, eval_X]; rfl

/-- germs of functions that are `O(‖x‖^N)` -/
def OI (S : Subalgebra ℂ (Germ (𝓝 (0:E)) ℂ))
    (hS : ∀ g ∈ S, ∃ u : E → ℂ, (u =O[𝓝 0] fun _ => (1:ℝ)) ∧ Germ.ofFun u = g) (N : ℕ) :
    Ideal S where
  carrier := {g | ∃ u : E → ℂ, (g : Germ (𝓝 (0:E)) ℂ) = Germ.ofFun u ∧ u =O[𝓝 0] fun x => ‖x‖ ^ N}
  add_mem' := by
    rintro a b ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    exact ⟨u + v, by simp only [Subalgebra.coe_add, hu, hv]; rfl, hu'.add hv'⟩
  zero_mem' := ⟨0, rfl, isBigO_zero _ _⟩
  smul_mem' := by
    rintro c a ⟨u, hu, hu'⟩
    obtain ⟨w, hw, hw'⟩ := hS c c.2
    refine ⟨w * u, ?_, ?_⟩
    · show ((c * a : S) : Germ (𝓝 (0:E)) ℂ) = _
      simp only [Subalgebra.coe_mul, hu, ← hw']; rfl
    · have := hw.mul hu'
      simp only [one_mul] at this
      exact this

theorem pow_le_OI (S : Subalgebra ℂ (Germ (𝓝 (0:E)) ℂ))
    (hS : ∀ g ∈ S, ∃ u : E → ℂ, (u =O[𝓝 0] fun _ => (1:ℝ)) ∧ Germ.ofFun u = g)
    (ℓ : ι → E → ℂ) (hℓ : ∀ i, (Germ.ofFun (ℓ i) : Germ (𝓝 (0:E)) ℂ) ∈ S)
    (hℓO : ∀ i, ℓ i =O[𝓝 0] fun x => ‖x‖) (N : ℕ) :
    ((idealOfVars ι ℂ).map (aeval (fun i => (⟨Germ.ofFun (ℓ i), hℓ i⟩ : S)))) ^ N ≤ OI S hS N := by
  induction N with
  | zero =>
    intro g _
    obtain ⟨u, hu, hu'⟩ := hS g g.2
    exact ⟨u, hu'.symm, by simpa using hu⟩
  | succ N ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    obtain ⟨u, hu, hu'⟩ := ih ha
    have h1 : (idealOfVars ι ℂ).map (aeval (fun i => (⟨Germ.ofFun (ℓ i), hℓ i⟩ : S))) ≤ OI S hS 1 := by
      rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨ℓ i, by simp, by simpa using hℓO i⟩
    obtain ⟨v, hv, hv'⟩ := h1 hb
    refine ⟨u * v, ?_, ?_⟩
    · simp only [Subalgebra.coe_mul, hu, hv]; rfl
    · have := hu'.mul hv'
      refine this.trans (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_))
      simp [pow_succ]

theorem hb_generic (S : Subalgebra ℂ (Germ (𝓝 (0:E)) ℂ))
    (hS : ∀ g ∈ S, ∃ u : E → ℂ, (u =O[𝓝 0] fun _ => (1:ℝ)) ∧ Germ.ofFun u = g)
    (ℓ : ι → E → ℂ) (hℓ : ∀ i, (Germ.ofFun (ℓ i) : Germ (𝓝 (0:E)) ℂ) ∈ S)
    (hℓO : ∀ i, ℓ i =O[𝓝 0] fun x => ‖x‖)
    (hpoly : ∀ (N : ℕ) (p : MvPolynomial ι ℂ),
      ((fun x => eval (fun i => ℓ i x) p) =O[𝓝 0] fun x => ‖x‖ ^ N) → p ∈ idealOfVars ι ℂ ^ N)
    (N : ℕ) (p : MvPolynomial ι ℂ)
    (hp : aeval (fun i => (⟨Germ.ofFun (ℓ i), hℓ i⟩ : S)) p ∈
      ((idealOfVars ι ℂ).map (aeval (fun i => (⟨Germ.ofFun (ℓ i), hℓ i⟩ : S)))) ^ N) :
    p ∈ idealOfVars ι ℂ ^ N := by
  obtain ⟨u, hu, hu'⟩ := pow_le_OI S hS ℓ hℓ hℓO N hp
  apply hpoly
  rw [ev_val] at hu
  exact hu'.congr' (Germ.coe_eq.mp hu).symm (Filter.EventuallyEq.refl _ _)

theorem mem_pow_of_hom_zero (p : MvPolynomial ι ℂ) (N : ℕ)
    (h : ∀ d < N, homogeneousComponent d p = 0) : p ∈ idealOfVars ι ℂ ^ N := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  have := congrArg (coeff m) (h _ hm)
  rw [coeff_homogeneousComponent] at this
  simpa using this

end GermPoly

end OMAH


namespace OMAM
open MvPolynomial OMA.S_mo_330563

noncomputable section

section GenModel
variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R]

theorem comap_span_le (ev : MvPolynomial ι k →ₐ[k] R)
    (ha : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ (idealOfVars ι k).map ev)
    (hb : ∀ N p, ev p ∈ ((idealOfVars ι k).map ev) ^ N → p ∈ idealOfVars ι k ^ N)
    {N : ℕ} (S : Set R) (L : Ideal (MvPolynomial ι k)) (hL : idealOfVars ι k ^ N ≤ L)
    (hS : ∀ s ∈ S, ∃ q ∈ L, s - ev q ∈ ((idealOfVars ι k).map ev) ^ N) :
    (Ideal.span S).comap ev ≤ L := by
  set M := (idealOfVars ι k).map ev with hM
  intro p hp
  have key : ∀ x ∈ Ideal.span S, ∃ q ∈ L, x - ev q ∈ M ^ N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨q1, hq1, h1⟩ := hy
      obtain ⟨q2, hq2, h2⟩ := hz
      refine ⟨q1 + q2, add_mem hq1 hq2, ?_⟩
      have := add_mem h1 h2
      rw [map_add]; convert this using 1; ring
    | smul a y hy ih2 =>
      obtain ⟨q, hq, h⟩ := ih2
      obtain ⟨b, hb⟩ := OMAH.model_approx ev ha N a
      refine ⟨b * q, Ideal.mul_mem_left _ _ hq, ?_⟩
      have h1 : (a - ev b) * y ∈ M ^ N := Ideal.mul_mem_right _ _ hb
      have h2 : ev b * (y - ev q) ∈ M ^ N := Ideal.mul_mem_left _ _ h
      have := add_mem h1 h2
      rw [map_mul, smul_eq_mul]
      convert this using 1; ring
  obtain ⟨q, hq, h⟩ := key _ hp
  have hpq : p - q ∈ idealOfVars ι k ^ N := hb N _ (by rw [map_sub]; exact h)
  have : p = q + (p - q) := by ring
  rw [this]
  exact add_mem hq (hL hpq)

end GenModel

theorem vars_sum {σ τ k : Type*} [Field k] : idealOfVars (σ ⊕ τ) k =
    (idealOfVars σ k).map (rename Sum.inl) ⊔ (idealOfVars τ k).map (rename Sum.inr) := by
  apply le_antisymm
  · rw [idealOfVars, Ideal.span_le]
    rintro _ ⟨i | i, rfl⟩
    · exact Ideal.mem_sup_left (by
        have := Ideal.mem_map_of_mem (rename (R := k) (Sum.inl : σ → σ ⊕ τ))
          (Ideal.subset_span ⟨i, rfl⟩ : (X i : MvPolynomial σ k) ∈ idealOfVars σ k)
        simpa using this)
    · exact Ideal.mem_sup_right (by
        have := Ideal.mem_map_of_mem (rename (R := k) (Sum.inr : τ → σ ⊕ τ))
          (Ideal.subset_span ⟨i, rfl⟩ : (X i : MvPolynomial τ k) ∈ idealOfVars τ k)
        simpa using this)
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, rename_X]
      exact Ideal.subset_span ⟨_, rfl⟩
    · rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, rename_X]
      exact Ideal.subset_span ⟨_, rfl⟩

theorem map_cj_vars {ι : Type*} :
    (idealOfVars ι ℂ).map (OMAH.cjE ι : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = idealOfVars ι ℂ := by
  have hX : ∀ i, (OMAH.cjE ι : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) (X i) = X i := by
    intro i; simp [OMAH.cjE]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, hX]
    exact Ideal.subset_span ⟨_, rfl⟩
  · conv_lhs => rw [idealOfVars]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hX]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)

variable {n : ℕ}

abbrev EE (n : ℕ) := Fin n → ℂ

/-- complex valued real analytic germs -/
def B (n : ℕ) : Subalgebra ℂ (Germ (𝓝 (0 : EE n)) ℂ) where
  carrier := {g | ∃ u : EE n → ℂ, AnalyticAt ℝ u 0 ∧ Germ.ofFun u = g}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, hu.mul hv, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add hv, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticAt_const, rfl⟩

theorem germ_sum {ι α R : Type*} [CommRing R] {l : Filter α} (s : Finset ι) (h : ι → α → R) :
    (∑ i ∈ s, (Germ.ofFun (h i) : Germ l R)) = Germ.ofFun (fun x => ∑ i ∈ s, h i x) := by
  have := map_sum (Germ.coeRingHom (R := R) l) h s
  rw [Germ.coe_coeRingHom] at this
  rw [← this]; congr 1; ext x; simp

theorem AC_le_B : localAnalytic ℂ (EE n) ≤ B n := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu.restrictScalars, rfl⟩

def zC (i : Fin n) : localAnalytic ℂ (EE n) :=
  ⟨Germ.ofFun (fun x => x i), fun x => x i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt 0, rfl⟩

noncomputable def evC (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] localAnalytic ℂ (EE n) := aeval zC

def zB (k : Fin n ⊕ Fin n) : B n :=
  ⟨Germ.ofFun (Sum.elim (fun i x => x i) (fun i x => (starRingEnd ℂ) (x i)) k), by
    rcases k with i | i
    · exact ⟨_, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).restrictScalars ℝ).analyticAt _, rfl⟩
    · exact ⟨_, (Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).restrictScalars ℝ)).analyticAt _, rfl⟩⟩

noncomputable def evB (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] B n := aeval zB

theorem haC (r : localAnalytic ℂ (EE n)) : ∃ c : ℂ,
    r - algebraMap ℂ _ c ∈ (idealOfVars (Fin n) ℂ).map (evC n) := by
  obtain ⟨u, hu, hr⟩ := r.2
  obtain ⟨g, hg, hev⟩ := OMAH.hadamard (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)
    (fun i => Pi.single i 1) (fun x => by
      ext j; simp [Finset.sum_apply, Pi.single_apply]) hu
  refine ⟨u 0, ?_⟩
  have : r - algebraMap ℂ _ (u 0) = ∑ i, evC n (X i) * ⟨Germ.ofFun (g i), g i, hg i, rfl⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, AddSubmonoidClass.coe_finsetSum,
      Subalgebra.coe_mul, evC, aeval_X, zC]
    rw [← hr]
    simp only [← Germ.coe_mul]
    rw [germ_sum]
    show Germ.ofFun (u - fun _ => u 0) = _
    apply Germ.coe_eq.mpr
    filter_upwards [hev] with x hx
    simp [hx]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))

theorem mB_mem (k : Fin n ⊕ Fin n) (b : B n) :
    zB k * b ∈ (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n) := by
  have : zB k = evB n (X k) := by simp [evB]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, rfl⟩))

def reL (i : Fin n) : EE n →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).restrictScalars ℝ)
def imL (i : Fin n) : EE n →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).restrictScalars ℝ)

theorem haB (r : B n) : ∃ c : ℂ,
    r - algebraMap ℂ _ c ∈ (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n) := by
  obtain ⟨u, hu, hr⟩ := r.2
  obtain ⟨g, hg, hev⟩ := OMAH.hadamard (𝕜 := ℝ) (Sum.elim reL imL)
    (Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)) (fun x => by
      ext j
      simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply, reL, imL]
      ) hu
  refine ⟨u 0, ?_⟩
  let G : Fin n ⊕ Fin n → B n := fun k => ⟨Germ.ofFun (g k), g k, hg k, rfl⟩
  have hk : ∀ k, (⟨Germ.ofFun (fun x => Sum.elim reL imL k x • g k x), _,
      ((Sum.elim reL imL k).analyticAt 0).smul (hg k), rfl⟩ : B n) ∈
      (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n) := by
    intro k
    rcases k with i | i
    · have : (⟨Germ.ofFun (fun x => Sum.elim reL imL (Sum.inl i) x • g (Sum.inl i) x), _,
          ((Sum.elim reL imL (Sum.inl i)).analyticAt 0).smul (hg (Sum.inl i)), rfl⟩ : B n) =
          zB (Sum.inl i) * ((1/2 : ℂ) • G (Sum.inl i)) + zB (Sum.inr i) * ((1/2 : ℂ) • G (Sum.inl i)) := by
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        refine Filter.Eventually.of_forall fun x => ?_
        simp only [zB, reL, Sum.elim_inl, Sum.elim_inr, Pi.constRingHom_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.real_smul,
          Complex.re_eq_add_conj, Function.const_apply]
        ring
      rw [this]; exact add_mem (mB_mem _ _) (mB_mem _ _)
    · have : (⟨Germ.ofFun (fun x => Sum.elim reL imL (Sum.inr i) x • g (Sum.inr i) x), _,
          ((Sum.elim reL imL (Sum.inr i)).analyticAt 0).smul (hg (Sum.inr i)), rfl⟩ : B n) =
          zB (Sum.inl i) * ((1/(2 * Complex.I)) • G (Sum.inr i)) +
            zB (Sum.inr i) * ((-1/(2 * Complex.I)) • G (Sum.inr i)) := by
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        refine Filter.Eventually.of_forall fun x => ?_
        simp only [zB, imL, Sum.elim_inl, Sum.elim_inr, Pi.constRingHom_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.proj_apply, Complex.imCLM_apply, Complex.real_smul,
          Complex.im_eq_sub_conj, Function.const_apply]
        ring
      rw [this]; exact add_mem (mB_mem _ _) (mB_mem _ _)
  have : r - algebraMap ℂ _ (u 0) = ∑ k, (⟨Germ.ofFun (fun x => Sum.elim reL imL k x • g k x), _,
      ((Sum.elim reL imL k).analyticAt 0).smul (hg k), rfl⟩ : B n) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, AddSubmonoidClass.coe_finsetSum]
    rw [← hr, germ_sum]
    show Germ.ofFun (u - fun _ => u 0) = _
    apply Germ.coe_eq.mpr
    filter_upwards [hev] with x hx
    simp [hx]
  rw [this]
  exact Ideal.sum_mem _ fun k _ => hk k

def M0 (n : ℕ) : Ideal (localAnalytic ℂ (EE n)) where
  carrier := {g | ∃ u : EE n → ℂ, AnalyticAt ℂ u 0 ∧ Germ.ofFun u = g.val ∧ u 0 = 0}
  add_mem' := by
    rintro a b ⟨u, hu, hua, hu0⟩ ⟨v, hv, hvb, hv0⟩
    exact ⟨u + v, hu.add hv, by simp only [Subalgebra.coe_add, ← hua, ← hvb]; rfl, by simp [hu0, hv0]⟩
  zero_mem' := ⟨0, analyticAt_const, rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨u, hu, hua, hu0⟩
    obtain ⟨w, hw, hwc⟩ := c.2
    refine ⟨w * u, hw.mul hu, ?_, by simp [hu0]⟩
    show _ = (c * a : localAnalytic ℂ (EE n)).val
    simp only [Subalgebra.coe_mul, ← hua, ← hwc]; rfl

theorem isUnit_of_ne (g : localAnalytic ℂ (EE n)) (w : EE n → ℂ) (hw : AnalyticAt ℂ w 0)
    (hg : Germ.ofFun w = g.val) (h0 : w 0 ≠ 0) : IsUnit g := by
  let b : localAnalytic ℂ (EE n) := ⟨Germ.ofFun (fun x => (w x)⁻¹), _, hw.inv h0, rfl⟩
  refine isUnit_iff_exists_inv'.mpr ⟨b, ?_⟩
  apply Subtype.ext
  rw [Subalgebra.coe_mul, ← hg]
  change Germ.ofFun (fun x => (w x)⁻¹ * w x) = Germ.ofFun (l := 𝓝 0) (fun _ => (1:ℂ))
  exact Germ.coe_eq.mpr ((hw.continuousAt.eventually_ne h0).mono fun x hx => inv_mul_cancel₀ hx)

theorem MC_le_M0 : (idealOfVars (Fin n) ℂ).map (evC n) ≤ M0 n := by
  rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show evC n (X i) ∈ M0 n
  refine ⟨fun x => x i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt 0,
    ?_, rfl⟩
  simp [evC, zC]

theorem M0_le_jac : M0 n ≤ Ideal.jacobson ⊥ := by
  rintro x ⟨u, hu, hux, hu0⟩
  rw [Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨v, hv, hvy⟩ := y.2
  refine isUnit_of_ne _ (u * v + fun _ => 1) ((hu.mul hv).add analyticAt_const) ?_ (by simp [hu0])
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, ← hux, ← hvy]; rfl

theorem exists_pow_le (J : Ideal (localAnalytic ℂ (EE n)))
    [FiniteDimensional ℂ (localAnalytic ℂ (EE n) ⧸ J)] :
    ∃ K, ((idealOfVars (Fin n) ℂ).map (evC n)) ^ K ≤ J := by
  set M := (idealOfVars (Fin n) ℂ).map (evC n) with hM
  have : IsScalarTower ℂ (localAnalytic ℂ (EE n) ⧸ J) (localAnalytic ℂ (EE n) ⧸ J) := by
    refine ⟨fun a b c => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    simp only [smul_eq_mul]
    rw [← map_mul]
    show Submodule.Quotient.mk ((a • b) * c) = a • Submodule.Quotient.mk (p := J) (b * c)
    rw [← Submodule.Quotient.mk_smul, smul_mul_assoc]
  have : IsArtinianRing (localAnalytic ℂ (EE n) ⧸ J) :=
    IsArtinianRing.of_finite ℂ (localAnalytic ℂ (EE n) ⧸ J)
  let f : ℕ →o (Ideal (localAnalytic ℂ (EE n) ⧸ J))ᵒᵈ :=
    ⟨fun k => OrderDual.toDual ((M ^ k).map (Ideal.Quotient.mk J)), fun a b hab =>
      Ideal.map_mono (Ideal.pow_le_pow_right hab)⟩
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes f
  have h1 : (M ^ k).map (Ideal.Quotient.mk J) = (M ^ (k+1)).map (Ideal.Quotient.mk J) :=
    congrArg OrderDual.ofDual (hk (k+1) (Nat.le_succ k))
  have hMfg : M.FG := by
    rw [hM, idealOfVars]
    exact Ideal.FG.map (Submodule.fg_span (Set.finite_range _)) _
  refine ⟨k, Submodule.le_of_le_smul_of_le_jacobson_bot (Ideal.FG.pow hMfg)
    ((MC_le_M0).trans M0_le_jac) ?_⟩
  have h2 : M ^ k ≤ ((M ^ (k+1)).map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := by
    rw [← h1]; exact Ideal.le_comap_map
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h2
  rw [smul_eq_mul, ← pow_succ', sup_comm]
  exact h2

def lB : Fin n ⊕ Fin n → EE n → ℂ := Sum.elim (fun i x => x i) (fun i x => (starRingEnd ℂ) (x i))

theorem eval_aeval' {σ τ : Type*} (x : τ → ℂ) (s : σ → MvPolynomial τ ℂ) (q : MvPolynomial σ ℂ) :
    eval x (aeval s q) = eval (fun k => eval x (s k)) q := by
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  show ((aeval x).comp (aeval s)) q = _
  rw [comp_aeval]; rfl

theorem poly_zero_of_vanish (q : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (h : ∀ x : EE n, eval (fun k => lB k x) q = 0) : q = 0 := by
  let σ : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Sum.elim (fun i => X (Sum.inl i) + C Complex.I * X (Sum.inr i))
      (fun i => X (Sum.inl i) - C Complex.I * X (Sum.inr i))
  let τ : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Sum.elim (fun i => C (1/2) * (X (Sum.inl i) + X (Sum.inr i)))
      (fun i => C (-Complex.I/2) * (X (Sum.inl i) - X (Sum.inr i)))
  have hinv : (aeval τ).comp (aeval σ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    apply MvPolynomial.funext
    intro x
    rcases k with i | i
    · simp [σ, τ]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [σ, τ]
      ring_nf
      rw [Complex.I_sq]
      ring
  have hq' : aeval σ q = 0 := by
    set q' := aeval σ q
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset q'
      (fun _ => (Finset.range (q'.totalDegree + 1)).image (Nat.cast : ℕ → ℂ))
    · intro i
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ _)
    · intro x hx
      have hr : ∀ k, (starRingEnd ℂ) (x k) = x k := by
        intro k
        obtain ⟨m, -, hm⟩ := Finset.mem_image.mp (hx k)
        rw [← hm]; simp
      rw [eval_aeval']
      convert h (fun i => x (Sum.inl i) + Complex.I * x (Sum.inr i)) using 3
      funext k
      rcases k with i | i
      · simp [σ, lB]
      · simp [σ, lB, hr]; ring
  have : q = ((aeval τ).comp (aeval σ)) q := by rw [hinv]; rfl
  rw [this, AlgHom.comp_apply, hq', map_zero]

theorem hbB : ∀ (N : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ),
    evB n p ∈ ((idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n)) ^ N →
      p ∈ idealOfVars (Fin n ⊕ Fin n) ℂ ^ N := by
  have hS : ∀ g ∈ B n, ∃ u : EE n → ℂ, (u =O[𝓝 0] fun _ => (1:ℝ)) ∧ Germ.ofFun u = g := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu.continuousAt.isBigO, rfl⟩
  have hℓO : ∀ k, lB (n := n) k =O[𝓝 0] fun x => ‖x‖ := by
    intro k
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
    rcases k with i | i
    · simpa [lB] using norm_le_pi_norm x i
    · simpa [lB] using norm_le_pi_norm x i
  have hhom : ∀ k (t : ℝ) (x : EE n), lB k (t • x) = t * lB k x := by
    intro k t x
    rcases k with i | i
    · simp [lB, Complex.real_smul]
    · simp [lB, Complex.real_smul]
  have hpoly : ∀ (N : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      ((fun x => eval (fun k => lB k x) p) =O[𝓝 0] fun x => ‖x‖ ^ N) →
        p ∈ idealOfVars (Fin n ⊕ Fin n) ℂ ^ N := by
    intro N p h
    apply OMAH.mem_pow_of_hom_zero
    intro d hd
    apply poly_zero_of_vanish
    intro x
    exact OMAH.hom_eval_zero_of_isBigO lB hhom p N h d hd x
  intro N p hp
  exact OMAH.hb_generic (B n) hS lB (fun k => (zB k).2) hℓO hpoly N p hp

def ιC : localAnalytic ℂ (EE n) →ₐ[ℂ] B n := Subalgebra.inclusion AC_le_B

def reB (b : B n) : localAnalytic ℝ (EE n) :=
  ⟨Germ.map Complex.re b.val, by
    obtain ⟨u, hu, hb⟩ := b.2
    exact ⟨_, (Complex.reCLM.analyticAt _).comp hu, by rw [← hb]; rfl⟩⟩

def imB (b : B n) : localAnalytic ℝ (EE n) :=
  ⟨Germ.map Complex.im b.val, by
    obtain ⟨u, hu, hb⟩ := b.2
    exact ⟨_, (Complex.imCLM.analyticAt _).comp hu, by rw [← hb]; rfl⟩⟩

def φR : localAnalytic ℝ (EE n) →+* B n where
  toFun a := ⟨Germ.map (fun t : ℝ => (t : ℂ)) a.val, by
    obtain ⟨u, hu, hb⟩ := a.2
    exact ⟨_, (Complex.ofRealCLM.analyticAt _).comp hu, by rw [← hb]; rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨u, -, hu⟩ := a.2
    obtain ⟨v, -, hv⟩ := b.2
    simp only [Subalgebra.coe_mul, ← hu, ← hv]
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
  map_zero' := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨u, -, hu⟩ := a.2
    obtain ⟨v, -, hv⟩ := b.2
    simp only [Subalgebra.coe_add, ← hu, ← hv]
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

def ψ : localAnalytic ℂ (EE n) →+* B n where
  toFun g := ⟨Germ.map (starRingEnd ℂ) g.val, by
    obtain ⟨u, hu, hb⟩ := g.2
    exact ⟨_, (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hu.restrictScalars,
      by rw [← hb]; rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨u, -, hu⟩ := a.2
    obtain ⟨v, -, hv⟩ := b.2
    simp only [Subalgebra.coe_mul, ← hu, ← hv]
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
  map_zero' := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨u, -, hu⟩ := a.2
    obtain ⟨v, -, hv⟩ := b.2
    simp only [Subalgebra.coe_add, ← hu, ← hv]
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)


theorem reB_add (a b : B n) : reB (a + b) = reB a + reB b := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  obtain ⟨v, -, hv⟩ := b.2
  show Germ.map _ (a + b : B n).val = (reB a).val + (reB b).val
  simp only [reB, Subalgebra.coe_add, ← hu, ← hv]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem imB_add (a b : B n) : imB (a + b) = imB a + imB b := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  obtain ⟨v, -, hv⟩ := b.2
  show Germ.map _ (a + b : B n).val = (imB a).val + (imB b).val
  simp only [imB, Subalgebra.coe_add, ← hu, ← hv]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem reB_mul (a b : B n) : reB (a * b) = reB a * reB b - imB a * imB b := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  obtain ⟨v, -, hv⟩ := b.2
  show Germ.map _ (a * b : B n).val = (reB a).val * (reB b).val - (imB a).val * (imB b).val
  simp only [reB, imB, Subalgebra.coe_mul, ← hu, ← hv]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem imB_mul (a b : B n) : imB (a * b) = reB a * imB b + imB a * reB b := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  obtain ⟨v, -, hv⟩ := b.2
  show Germ.map _ (a * b : B n).val = (reB a).val * (imB b).val + (imB a).val * (reB b).val
  simp only [reB, imB, Subalgebra.coe_mul, ← hu, ← hv]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem reB_zero : reB (0 : B n) = 0 := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem imB_zero : imB (0 : B n) = 0 := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem reB_φR (a : localAnalytic ℝ (EE n)) : reB (φR a) = a := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  show Germ.map _ (Germ.map _ a.val) = a.val
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem imB_φR (a : localAnalytic ℝ (EE n)) : imB (φR a) = 0 := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  show Germ.map _ (Germ.map _ a.val) = (0 : localAnalytic ℝ (EE n)).val
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem reB_Iφ (a : localAnalytic ℝ (EE n)) : reB (algebraMap ℂ (B n) Complex.I * φR a) = 0 := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  show Germ.map _ ((algebraMap ℂ (B n) Complex.I).val * (Germ.map _ a.val)) =
    (0 : localAnalytic ℝ (EE n)).val
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem imB_Iφ (a : localAnalytic ℝ (EE n)) : imB (algebraMap ℂ (B n) Complex.I * φR a) = a := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := a.2
  show Germ.map _ ((algebraMap ℂ (B n) Complex.I).val * (Germ.map _ a.val)) = a.val
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem decomp (b : B n) : b = φR (reB b) + algebraMap ℂ (B n) Complex.I * φR (imB b) := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := b.2
  show b.val = Germ.map _ (Germ.map _ b.val) +
    (algebraMap ℂ (B n) Complex.I).val * Germ.map _ (Germ.map _ b.val)
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by
    simp only [Function.comp_apply]; rw [mul_comm]; exact (Complex.re_add_im _).symm)

theorem reB_ψ (g : localAnalytic ℂ (EE n)) : reB (ψ g) = reB (ιC g) := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := g.2
  show Germ.map _ (Germ.map _ g.val) = Germ.map _ g.val
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem imB_ψ (g : localAnalytic ℂ (EE n)) : imB (ψ g) = - imB (ιC g) := by
  apply Subtype.ext
  obtain ⟨u, -, hu⟩ := g.2
  show Germ.map _ (Germ.map _ g.val) = - Germ.map _ g.val
  rw [← hu]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)

theorem ιC_evC : (ιC (n := n)).comp (evC n) = (evB n).comp (rename Sum.inl) := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp [evC, evB, ιC, zC, zB]

theorem ψ_evC (p : MvPolynomial (Fin n) ℂ) :
    ψ (evC n p) = evB n (rename Sum.inr (OMAH.cjE (Fin n) p)) := by
  have : (ψ (n := n)).comp (evC n).toRingHom =
      ((evB n).toRingHom.comp (rename Sum.inr).toRingHom).comp (OMAH.cjE (Fin n)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      apply Subtype.ext
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe,
        OMAH.cjE, MvPolynomial.mapEquiv_apply, map_C, rename_C, evB, aeval_C]
      show Germ.map (starRingEnd ℂ) ((evC n (C r)).val) = _
      rw [show evC n (C r) = algebraMap ℂ _ r from aeval_C _ _]
      exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp)
    · intro i
      apply Subtype.ext
      simp [ψ, evC, evB, zC, zB, OMAH.cjE]
      rfl
  exact congrArg (fun F => F p) this

theorem map_ιC_le : ((idealOfVars (Fin n) ℂ).map (evC n)).map (ιC (n := n)) ≤
    (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show ιC (evC n (X i)) ∈ (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n)
  have : ιC (evC n (X i)) = evB n (X (Sum.inl i)) := by
    rw [← AlgHom.comp_apply, ιC_evC]; simp
  rw [this]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)

theorem map_ψ_le : ((idealOfVars (Fin n) ℂ).map (evC n)).map (ψ (n := n)) ≤
    (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show ψ (evC n (X i)) ∈ (idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n)
  rw [ψ_evC]
  simp only [OMAH.cjE, MvPolynomial.mapEquiv_apply, map_X, rename_X]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)

variable (f : EE n → ℂ)

def SC : Set (localAnalytic ℂ (EE n)) :=
  {g | ∃ v : EE n, g.val = Germ.ofFun (fun x => fderiv ℂ f x v)}
def SR : Set (localAnalytic ℝ (EE n)) :=
  {g | ∃ v : EE n, g.val = Germ.ofFun (fun x => fderiv ℝ (Complex.re ∘ f) x v)}
def JB : Ideal (B n) := Ideal.span (ιC '' SC f ∪ ψ '' SC f)

theorem JC_eq : jacobian ℂ (EE n) f = Ideal.span (SC f) := rfl
theorem JR_eq : jacobian ℝ (EE n) (Complex.re ∘ f) = Ideal.span (SR f) := rfl

variable {f}

theorem hderiv (hf : AnalyticAt ℂ f 0) : ∀ᶠ x in 𝓝 (0 : EE n), ∀ v,
    fderiv ℝ (Complex.re ∘ f) x v = (fderiv ℂ f x v).re ∧
    fderiv ℝ (Complex.im ∘ f) x v = (fderiv ℂ f x v).im := by
  filter_upwards [hf.eventually_analyticAt] with x hx
  intro v
  have h := hx.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (Complex.re ∘ f) _ x := Complex.reCLM.hasFDerivAt.comp x h
  have h2 : HasFDerivAt (Complex.im ∘ f) _ x := Complex.imCLM.hasFDerivAt.comp x h
  rw [h1.fderiv, h2.fderiv]
  simp

theorem D1 (hf : AnalyticAt ℂ f 0) {g} (hg : g ∈ SC f) : reB (ιC g) ∈ SR f := by
  obtain ⟨v, hv⟩ := hg
  refine ⟨v, ?_⟩
  show Germ.map _ g.val = _
  rw [hv]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hderiv hf] with x hx
  simp [(hx v).1]

theorem D2 (hf : AnalyticAt ℂ f 0) {g} (hg : g ∈ SC f) : imB (ιC g) ∈ SR f := by
  obtain ⟨v, hv⟩ := hg
  refine ⟨-Complex.I • v, ?_⟩
  show Germ.map _ g.val = _
  rw [hv]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hderiv hf] with x hx
  simp [(hx _).1]

theorem fderiv_mem (hf : AnalyticAt ℂ f 0) (v : EE n) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x v) 0 :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

theorem E1 (hf : AnalyticAt ℂ f 0) {s} (hs : s ∈ SR f) : ∃ g ∈ SC f,
    φR s = (ιC g + ψ g) * algebraMap ℂ (B n) (1/2) := by
  obtain ⟨v, hv⟩ := hs
  refine ⟨⟨Germ.ofFun (fun x => fderiv ℂ f x v), _, fderiv_mem hf v, rfl⟩, ⟨v, rfl⟩, ?_⟩
  apply Subtype.ext
  show Germ.map _ s.val = _
  rw [hv]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hderiv hf] with x hx
  simp only [Function.comp_apply, (hx v).1, Complex.re_eq_add_conj]
  simp [div_eq_mul_inv]

def TI (f : EE n → ℂ) : Ideal (B n) where
  carrier := {b | reB b ∈ jacobian ℝ (EE n) (Complex.re ∘ f) ∧ imB b ∈ jacobian ℝ (EE n) (Complex.re ∘ f)}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [reB_add]; exact add_mem h1 h3, by rw [imB_add]; exact add_mem h2 h4⟩
  zero_mem' := ⟨by rw [reB_zero]; exact zero_mem _, by rw [imB_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro c b ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, reB_mul]
      exact sub_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
    · rw [smul_eq_mul, imB_mul]
      exact add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)

theorem JB_le (hf : AnalyticAt ℂ f 0) : JB f ≤ TI f := by
  rw [JB, Ideal.span_le]
  rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact ⟨Ideal.subset_span (D1 hf hg), Ideal.subset_span (D2 hf hg)⟩
  · refine ⟨?_, ?_⟩
    · rw [reB_ψ]; exact Ideal.subset_span (D1 hf hg)
    · rw [imB_ψ]; exact neg_mem (Ideal.subset_span (D2 hf hg))

theorem φR_mem (hf : AnalyticAt ℂ f 0) {a} (ha : a ∈ jacobian ℝ (EE n) (Complex.re ∘ f)) :
    φR a ∈ JB f := by
  have : jacobian ℝ (EE n) (Complex.re ∘ f) ≤ (JB f).comap φR := by
    rw [JR_eq, Ideal.span_le]
    intro s hs
    obtain ⟨g, hg, he⟩ := E1 hf hs
    show φR s ∈ JB f
    rw [he]
    exact Ideal.mul_mem_right _ _ (add_mem (Ideal.subset_span (Or.inl ⟨g, hg, rfl⟩))
      (Ideal.subset_span (Or.inr ⟨g, hg, rfl⟩)))
  exact this ha

theorem mem_JB_iff (hf : AnalyticAt ℂ f 0) (b : B n) :
    b ∈ JB f ↔ reB b ∈ jacobian ℝ (EE n) (Complex.re ∘ f) ∧
      imB b ∈ jacobian ℝ (EE n) (Complex.re ∘ f) := by
  refine ⟨fun h => JB_le hf h, fun ⟨h1, h2⟩ => ?_⟩
  rw [decomp b]
  exact add_mem (φR_mem hf h1) (Ideal.mul_mem_left _ _ (φR_mem hf h2))

def IC (f : EE n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) := (jacobian ℂ (EE n) f).comap (evC n)
def LL (f : EE n → ℂ) : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  (IC f).map (rename Sum.inl) ⊔
    ((IC f).map (OMAH.cjE (Fin n) : MvPolynomial (Fin n) ℂ →+* _)).map (rename Sum.inr)

theorem ιC_mem {g} (hg : g ∈ jacobian ℂ (EE n) f) : ιC g ∈ JB f := by
  have : jacobian ℂ (EE n) f ≤ (JB f).comap (ιC (n := n)) := by
    rw [JC_eq, Ideal.span_le]
    intro s hs
    exact Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩)
  exact this hg

theorem ψ_mem {g} (hg : g ∈ jacobian ℂ (EE n) f) : ψ g ∈ JB f := by
  have : jacobian ℂ (EE n) f ≤ (JB f).comap (ψ (n := n)) := by
    rw [JC_eq, Ideal.span_le]
    intro s hs
    exact Ideal.subset_span (Or.inr ⟨s, hs, rfl⟩)
  exact this hg

variable {K : ℕ} (hK : ((idealOfVars (Fin n) ℂ).map (evC n)) ^ K ≤ jacobian ℂ (EE n) f)
include hK

theorem vars_le_IC : idealOfVars (Fin n) ℂ ^ K ≤ IC f := by
  intro p hp
  show evC n p ∈ jacobian ℂ (EE n) f
  apply hK
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hp

theorem vars2_le_LL : idealOfVars (Fin n ⊕ Fin n) ℂ ^ (K + K) ≤ LL f := by
  rw [vars_sum]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ ?_)
  · rw [← Ideal.map_pow]; exact Ideal.map_mono (vars_le_IC hK)
  · rw [← Ideal.map_pow]; apply Ideal.map_mono
    rw [← map_cj_vars, ← Ideal.map_pow]; exact Ideal.map_mono (vars_le_IC hK)

omit hK in
theorem LL_le : LL f ≤ (JB f).comap (evB n) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun p hp => ?_)
    (Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr fun p hp => ?_))
  · show evB n (rename Sum.inl p) ∈ JB f
    rw [← AlgHom.comp_apply, ← ιC_evC, AlgHom.comp_apply]
    exact ιC_mem hp
  · show evB n (rename Sum.inr (OMAH.cjE (Fin n) p)) ∈ JB f
    rw [← ψ_evC]
    exact ψ_mem hp

theorem comap_JB : (JB f).comap (evB n) = LL f := by
  have hK' : ((idealOfVars (Fin n) ℂ).map (evC n)) ^ (K + K) ≤ jacobian ℂ (EE n) f :=
    (Ideal.pow_le_pow_right (by omega)).trans hK
  refine le_antisymm (comap_span_le (evB n) haB hbB (N := K + K) _ (LL f) (vars2_le_LL hK) ?_) LL_le
  have approx : ∀ g ∈ SC f, ∃ P ∈ IC f,
      g - evC n P ∈ ((idealOfVars (Fin n) ℂ).map (evC n)) ^ (K + K) := by
    intro g hg
    obtain ⟨P, hP⟩ := OMAH.model_approx (evC n) haC (K + K) g
    refine ⟨P, ?_, hP⟩
    show evC n P ∈ jacobian ℂ (EE n) f
    have := sub_mem (Ideal.subset_span hg : g ∈ jacobian ℂ (EE n) f) (hK' hP)
    rwa [sub_sub_cancel] at this
  rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · obtain ⟨P, hPI, hP⟩ := approx g hg
    refine ⟨rename Sum.inl P, Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hPI), ?_⟩
    rw [← AlgHom.comp_apply (evB n), ← ιC_evC, AlgHom.comp_apply, ← map_sub]
    have := Ideal.mem_map_of_mem (ιC (n := n)) hP
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono map_ιC_le _ this
  · obtain ⟨P, hPI, hP⟩ := approx g hg
    refine ⟨rename Sum.inr (OMAH.cjE (Fin n) P),
      Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hPI)), ?_⟩
    rw [← ψ_evC, ← map_sub]
    have := Ideal.mem_map_of_mem (ψ (n := n)) hP
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono map_ψ_le _ this

theorem MB_le_JB : ((idealOfVars (Fin n ⊕ Fin n) ℂ).map (evB n)) ^ (K + K) ≤ JB f := by
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  exact (vars2_le_LL hK).trans LL_le

end

end OMAM

namespace OMAF
open MvPolynomial OMA.S_mo_330563 OMAM OMAH

theorem finite_conj_quot {ι : Type*} (I : Ideal (MvPolynomial ι ℂ))
    [Module.Finite ℂ (MvPolynomial ι ℂ ⧸ I)] :
    Module.Finite ℂ (MvPolynomial ι ℂ ⧸ I.map (cjE ι : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ)) := by
  apply Module.Finite.of_equiv_equiv (starRingAut : ℂ ≃+* ℂ)
    (Ideal.quotientEquiv I (I.map (cjE ι : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ)) (cjE ι) rfl)
  ext c
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, Ideal.quotientEquiv_mk]
  congr 1
  simp [cjE, MvPolynomial.algebraMap_eq]

variable {n : ℕ}

theorem φR_alg (r : ℝ) : φR (algebraMap ℝ (localAnalytic ℝ (EE n)) r) = algebraMap ℂ (B n) (r : ℂ) := by
  apply Subtype.ext
  rfl

theorem φR_smul (r : ℝ) (a : localAnalytic ℝ (EE n)) :
    φR (r • a) = algebraMap ℂ (B n) (r : ℂ) * φR a := by
  rw [Algebra.smul_def, map_mul, φR_alg]

theorem cplx_part (f : EE n → ℂ)
    (hfin : FiniteDimensional ℂ (milnorAlgebra ℂ (EE n) f)) :
    FiniteDimensional ℂ (B n ⧸ JB f) ∧
    Module.finrank ℂ (B n ⧸ JB f) = Module.finrank ℂ (milnorAlgebra ℂ (EE n) f) ^ 2 := by
  haveI := hfin
  obtain ⟨K, hK⟩ := exists_pow_le (jacobian ℂ (EE n) f)
  have eC := model_equiv (evC n) haC (jacobian ℂ (EE n) f) hK
  have hμ : Module.finrank ℂ (milnorAlgebra ℂ (EE n) f) =
      Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ IC f) := eC.toLinearEquiv.finrank_eq.symm
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ IC f) :=
    Module.Finite.equiv eC.symm.toLinearEquiv
  haveI := finite_conj_quot (IC f)
  have eB := model_equiv (evB n) haB (JB f) (MB_le_JB hK)
  have eB' := (Ideal.quotientEquivAlgOfEq ℂ (comap_JB hK).symm).trans eB
  haveI : Module.Finite ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ LL f) := finite_sum_quot _ _
  have hLL : Module.finrank ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ LL f) =
      Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ IC f) ^ 2 := by
    rw [LL, finrank_sum_quot, ← finrank_conj_quot, sq]
  refine ⟨Module.Finite.equiv eB'.toLinearEquiv, ?_⟩
  rw [hμ, ← hLL]
  exact eB'.toLinearEquiv.finrank_eq.symm

noncomputable def PP (f : EE n → ℂ) :
    (localAnalytic ℝ (EE n) × localAnalytic ℝ (EE n)) →ₗ[ℝ] (B n ⧸ JB f) where
  toFun p := Ideal.Quotient.mk (JB f) (φR p.1 + algebraMap ℂ (B n) Complex.I * φR p.2)
  map_add' p q := by
    rw [← RingHom.map_add (Ideal.Quotient.mk (JB f))]
    congr 1
    rw [Prod.fst_add, Prod.snd_add, RingHom.map_add, RingHom.map_add]
    ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, φR_smul, RingHom.id_apply]
    rw [← algebraMap_smul ℂ r, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, Algebra.smul_def]
    congr 1
    simp only [Complex.coe_algebraMap]
    ring

theorem real_part (f : EE n → ℂ) (hf : AnalyticAt ℂ f 0)
    (hB : FiniteDimensional ℂ (B n ⧸ JB f)) :
    FiniteDimensional ℝ (milnorAlgebra ℝ (EE n) (Complex.re ∘ f)) ∧
    Module.finrank ℝ (milnorAlgebra ℝ (EE n) (Complex.re ∘ f)) =
      Module.finrank ℂ (B n ⧸ JB f) := by
  haveI : Module.Finite ℝ (B n ⧸ JB f) := Module.Finite.trans ℂ _
  haveI : Module.Free ℂ (B n ⧸ JB f) := Module.Free.of_divisionRing _ _
  have hRB : Module.finrank ℝ (B n ⧸ JB f) = 2 * Module.finrank ℂ (B n ⧸ JB f) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  have hPsurj : Function.Surjective (PP f) := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨(reB b, imB b), by
      show Ideal.Quotient.mk _ _ = _
      rw [← decomp]⟩
  let JR := jacobian ℝ (EE n) (Complex.re ∘ f)
  let V := milnorAlgebra ℝ (EE n) (Complex.re ∘ f)
  let Q : (localAnalytic ℝ (EE n) × localAnalytic ℝ (EE n)) →ₗ[ℝ] V × V :=
    LinearMap.prodMap (Ideal.Quotient.mkₐ ℝ JR).toLinearMap (Ideal.Quotient.mkₐ ℝ JR).toLinearMap
  have hQsurj : Function.Surjective Q := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(a, c), rfl⟩
  have hker : LinearMap.ker (PP f) = LinearMap.ker Q := by
    ext ⟨a, c⟩
    simp only [LinearMap.mem_ker]
    change Ideal.Quotient.mk (JB f) _ = 0 ↔
      ((Ideal.Quotient.mk JR a, Ideal.Quotient.mk JR c) : V × V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_JB_iff hf, Prod.mk_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, reB_add, imB_add,
      reB_φR, imB_φR, reB_Iφ, imB_Iφ, add_zero, zero_add]
  have e : (V × V) ≃ₗ[ℝ] (B n ⧸ JB f) :=
    (Q.quotKerEquivOfSurjective hQsurj).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans ((PP f).quotKerEquivOfSurjective hPsurj))
  haveI : Module.Finite ℝ (V × V) := Module.Finite.equiv e.symm
  haveI : Module.Finite ℝ V := Module.Finite.of_surjective (LinearMap.fst ℝ V V) Prod.fst_surjective
  haveI : Module.Free ℝ V := Module.Free.of_divisionRing _ _
  refine ⟨inferInstance, ?_⟩
  have := e.finrank_eq
  rw [Module.finrank_prod, hRB] at this
  change Module.finrank ℝ V = _
  omega

theorem main_re (f : EE n → ℂ) (hf : AnalyticAt ℂ f 0)
    (hfin : FiniteDimensional ℂ (milnorAlgebra ℂ (EE n) f)) :
    FiniteDimensional ℝ (milnorAlgebra ℝ (EE n) (Complex.re ∘ f)) ∧
    Module.finrank ℝ (milnorAlgebra ℝ (EE n) (Complex.re ∘ f)) =
      Module.finrank ℂ (milnorAlgebra ℂ (EE n) f) ^ 2 := by
  obtain ⟨h1, h2⟩ := cplx_part f hfin
  obtain ⟨h3, h4⟩ := real_part f hf h1
  exact ⟨h3, h4.trans h2⟩

theorem jac_eq (f : EE n → ℂ) (hf : AnalyticAt ℂ f 0) :
    jacobian ℂ (EE n) (fun x => -Complex.I * f x) = jacobian ℂ (EE n) f := by
  have hg : AnalyticAt ℂ (fun x => -Complex.I * f x) 0 := analyticAt_const.mul hf
  have hd : ∀ v, ∀ᶠ x in 𝓝 (0 : EE n),
      fderiv ℂ (fun x => -Complex.I * f x) x v = -Complex.I * fderiv ℂ f x v := by
    intro v
    filter_upwards [hf.eventually_analyticAt] with x hx
    rw [fderiv_const_mul hx.differentiableAt]; simp
  apply le_antisymm
  · rw [jacobian, Ideal.span_le]
    rintro s ⟨v, hv⟩
    have : s = algebraMap ℂ _ (-Complex.I) *
        ⟨Germ.ofFun (fun x => fderiv ℂ f x v), _, fderiv_mem hf v, rfl⟩ := by
      apply Subtype.ext
      rw [hv]
      change _ = ((fun _ => -Complex.I : EE n → ℂ) : Germ (𝓝 (0 : EE n)) ℂ) *
        Germ.ofFun (fun x => fderiv ℂ f x v)
      rw [← Germ.coe_mul]
      refine Germ.coe_eq.mpr ((hd v).mono fun x hx => ?_)
      show fderiv ℂ (fun x => -Complex.I * f x) x v = -Complex.I * fderiv ℂ f x v
      exact hx
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  · rw [jacobian, Ideal.span_le]
    rintro s ⟨v, hv⟩
    have : s = algebraMap ℂ _ Complex.I *
        ⟨Germ.ofFun (fun x => fderiv ℂ (fun x => -Complex.I * f x) x v), _, fderiv_mem hg v, rfl⟩ := by
      apply Subtype.ext
      rw [hv]
      change _ = ((fun _ => Complex.I : EE n → ℂ) : Germ (𝓝 (0 : EE n)) ℂ) *
        Germ.ofFun (fun x => fderiv ℂ (fun x => -Complex.I * f x) x v)
      rw [← Germ.coe_mul]
      refine Germ.coe_eq.mpr ((hd v).mono fun x hx => ?_)
      show fderiv ℂ f x v = Complex.I * fderiv ℂ (fun x => -Complex.I * f x) x v
      rw [hx, ← mul_assoc]; simp
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

end OMAF

theorem OMA.solution : type_of% @OMA.S_mo_330563.main := by
  intro n f hf hfin
  obtain ⟨h1, h2⟩ := OMAF.main_re f hf hfin
  have hg : AnalyticAt ℂ (fun x => -Complex.I * f x) 0 := analyticAt_const.mul hf
  have hJ := OMAF.jac_eq f hf
  have hre : Complex.im ∘ f = Complex.re ∘ (fun x => -Complex.I * f x) := by
    funext x; simp
  have hfin' : FiniteDimensional ℂ
      (OMA.S_mo_330563.milnorAlgebra ℂ _ (fun x => -Complex.I * f x)) := by
    unfold OMA.S_mo_330563.milnorAlgebra; rw [hJ]; exact hfin
  obtain ⟨h3, h4⟩ := OMAF.main_re _ hg hfin'
  have h5 : Module.finrank ℂ (OMA.S_mo_330563.milnorAlgebra ℂ _ (fun x => -Complex.I * f x)) =
      Module.finrank ℂ (OMA.S_mo_330563.milnorAlgebra ℂ _ f) := by
    unfold OMA.S_mo_330563.milnorAlgebra; rw [hJ]
  rw [hre]
  exact ⟨h1, h3, h2, h4.trans (by rw [h5])⟩

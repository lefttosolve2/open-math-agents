import OMAStatements.S_mo_181084

open scoped BigOperators TensorProduct

namespace OMA.S_mo_181084

noncomputable section

variable {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A] {n : ℕ}

omit [CharZero k] in
private theorem permute_tprod (σ : Equiv.Perm (Fin n)) (a : Fin n → A) :
    permute k A n σ (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (a ∘ σ.symm) :=
  PiTensorProduct.reindex_tprod (R := k) (s := fun _ : Fin n ↦ A) σ a

omit [CharZero k] in
private theorem permute_comp (σ τ : Equiv.Perm (Fin n)) (x : Tensor k A n) :
    permute k A n τ (permute k A n σ x) = permute k A n (τ * σ) x :=
  PiTensorProduct.reindex_reindex (R := k) (s := fun _ : Fin n ↦ A) σ τ x

private theorem project_fixed (x : symmetric k A n) :
    project k A n x.1 = x := by
  apply Subtype.ext
  change average k A n x.1 = x.1
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : k) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hx (σ : Equiv.Perm (Fin n)) : permute k A n σ x.1 = x.1 := x.2 σ
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    weight, inv_mul_cancel₀ hc, one_smul]

omit [CharZero k] in
/-- Averaging is right-linear over the fixed algebra. -/
private theorem project_mul_fixed (x : Tensor k A n) (y : symmetric k A n) :
    project k A n (x * y.1) = project k A n x * y := by
  apply Subtype.ext
  change average k A n (x * y.1) = average k A n x * y.1
  have hy (σ : Equiv.Perm (Fin n)) : permute k A n σ y.1 = y.1 := y.2 σ
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    map_mul, hy, Finset.sum_mul, smul_mul_assoc]

private theorem lift_maximal_left (I : Ideal (symmetric k A n)) (hI : I.IsMaximal) :
    ∃ J : Ideal (Tensor k A n), J.IsMaximal ∧
      J.comap (symmetric k A n).val.toRingHom = I := by
  let s := (symmetric k A n).val '' (I : Set (symmetric k A n))
  let K : Ideal (Tensor k A n) := Submodule.span (Tensor k A n) s
  have hK {x : Tensor k A n} (hx : x ∈ K) (a : Tensor k A n) :
      project k A n (a * x) ∈ I := by
    change x ∈ Submodule.span (Tensor k A n) s at hx
    induction hx using Submodule.span_induction generalizing a with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Subalgebra.val_apply, project_mul_fixed]
      exact I.mul_mem_left _ hy
    | zero => simpa only [mul_zero, map_zero] using I.zero_mem
    | add x y _ _ hx hy => simpa only [mul_add, map_add] using I.add_mem (hx a) (hy a)
    | smul x y _ hy =>
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (a * x)
  have hproper : K ≠ ⊤ := by
    intro h
    have h₁ : (1 : Tensor k A n) ∈ K := h ▸ Submodule.mem_top
    have hproj : project k A n (1 : Tensor k A n) = 1 :=
      project_fixed (1 : symmetric k A n)
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I
      (by simpa only [one_mul, hproj] using hK h₁ 1) isUnit_one)
  obtain ⟨J, hJ, hKJ⟩ := Ideal.exists_le_maximal K hproper
  refine ⟨J, hJ, (hI.eq_of_le ?_ ?_).symm⟩
  · intro h
    apply hJ.ne_top
    apply Ideal.eq_top_of_isUnit_mem J _ isUnit_one
    have h₁ : (1 : symmetric k A n) ∈ J.comap (symmetric k A n).val.toRingHom :=
      h ▸ Submodule.mem_top
    simpa only [Ideal.mem_comap, map_one] using h₁
  · intro x hx
    exact hKJ (Submodule.subset_span ⟨x, hx, rfl⟩)

private def liftEvaluation {F : Type*} [Field F] [Algebra ℚ F] (x : F)
    (hx : ∀ p : atZero.primeCompl, Polynomial.aeval x (p : Polynomial ℚ) ≠ 0) :
    LocalPolynomial →ₐ[ℚ] F :=
  IsLocalization.liftAlgHom (M := atZero.primeCompl)
    (f := Polynomial.aeval x) (fun p ↦ isUnit_iff_ne_zero.mpr (hx p))

private theorem liftEvaluation_polynomial {F : Type*} [Field F] [Algebra ℚ F] (x : F)
    (hx : ∀ p : atZero.primeCompl, Polynomial.aeval x (p : Polynomial ℚ) ≠ 0)
    (p : Polynomial ℚ) :
    liftEvaluation x hx (algebraMap (Polynomial ℚ) LocalPolynomial p) =
      Polynomial.aeval x p :=
  IsLocalization.lift_eq _ p

private theorem atZero_denominator (p : atZero.primeCompl) :
    Polynomial.aeval (0 : ℚ) (p : Polynomial ℚ) ≠ 0 :=
  p.2

private def atZeroEvaluation : LocalPolynomial →ₐ[ℚ] ℚ :=
  liftEvaluation 0 atZero_denominator

private def transcendentalEvaluation {F : Type*} [Field F] [Algebra ℚ F] (x : F)
    (hx : Transcendental ℚ x) : LocalPolynomial →ₐ[ℚ] F :=
  liftEvaluation x (fun p hp ↦ hx ⟨p, fun h ↦ p.2 (h ▸ atZero.zero_mem), hp⟩)

/-- Evaluate each position separately and multiply in a commutative target. -/
private def evaluateFactors {F : Type*} [CommRing F] [Algebra k F]
    (ψ : Fin n → A →ₐ[k] F) : Tensor k A n →ₐ[k] F :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin n) F).compLinearMap (fun i ↦ (ψ i).toLinearMap))
    (by simp [MultilinearMap.mkPiAlgebra_apply])
    (by
      intro a b
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])

omit [CharZero k] in
private theorem evaluateFactors_tprod {F : Type*} [CommRing F] [Algebra k F]
    (ψ : Fin n → A →ₐ[k] F) (a : Fin n → A) :
    evaluateFactors ψ (PiTensorProduct.tprod k a) = ∏ i, ψ i (a i) := by
  change PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin n) F).compLinearMap (fun i ↦ (ψ i).toLinearMap))
    (PiTensorProduct.tprod k a) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

omit [CharZero k] in
private theorem eval_surjective {B : Type*} [Ring B] [Algebra k B]
    (f : B →ₐ[k] k) : Function.Surjective f :=
  fun r ↦ ⟨algebraMap k B r, by simp⟩

private theorem local_simple_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module LocalPolynomial V] [IsScalarTower ℚ LocalPolynomial V] :
    IsSimpleModule LocalPolynomial V ↔
      ∃ e : V ≃ₗ[ℚ] ℚ, ∀ (a : LocalPolynomial) (v : V),
        e (a • v) = atZeroEvaluation a * e v := by
  constructor
  · intro hs
    let _ := hs
    have hker : Module.annihilator LocalPolynomial V = RingHom.ker atZeroEvaluation.toRingHom :=
      (IsLocalRing.eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := LocalPolynomial)
        (M := V))).trans
        (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective
          (f := atZeroEvaluation.toRingHom) (eval_surjective atZeroEvaluation))).symm
    have hact (a : LocalPolynomial) (w : V) : a • w = atZeroEvaluation a • w := by
      have hm : a - algebraMap ℚ LocalPolynomial (atZeroEvaluation a) ∈
          Module.annihilator LocalPolynomial V := by
        rw [hker, RingHom.mem_ker]
        change atZeroEvaluation (a - algebraMap ℚ LocalPolynomial (atZeroEvaluation a)) = 0
        simp
      simpa only [sub_smul, algebraMap_smul, sub_eq_zero] using Module.mem_annihilator.mp hm w
    let _ := IsSimpleModule.nontrivial LocalPolynomial V
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let f := LinearMap.toSpanSingleton ℚ V v
    have hf : Function.Bijective f := by
      constructor
      · intro r s hrs
        have hr : (r - s) • v = 0 := by
          change r • v = s • v at hrs
          rw [sub_smul, hrs, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hr).resolve_right hv)
      · intro w
        obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective LocalPolynomial hv w
        exact ⟨atZeroEvaluation a, (hact a v).symm.trans ha⟩
    let e := (LinearEquiv.ofBijective f hf).symm
    refine ⟨e, ?_⟩
    intro a w
    rw [hact, map_smul, smul_eq_mul]
  · rintro ⟨e, he⟩
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨e.symm.injective.nontrivial, ?_⟩
    intro v hv w
    have hev : e v ≠ 0 := fun h ↦ hv (e.injective (h.trans e.map_zero.symm))
    refine ⟨algebraMap ℚ LocalPolynomial (e w / e v), e.injective ?_⟩
    change e (algebraMap ℚ LocalPolynomial (e w / e v) • v) = e w
    rw [he, AlgHom.commutes, Algebra.algebraMap_self_apply, div_mul_cancel₀ _ hev]

private theorem different_square_ideals :
    ∃ I J : Ideal (symmetric ℚ LocalPolynomial 2), I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let t : RatFunc ℚ := RatFunc.X
  have ht : Transcendental ℚ t := RatFunc.transcendental_X
  have hti : Transcendental ℚ t⁻¹ := fun h ↦ ht (IsAlgebraic.inv_iff.mp h)
  have ht0 : t ≠ 0 := RatFunc.X_ne_zero
  let x : LocalPolynomial := algebraMap (Polynomial ℚ) LocalPolynomial Polynomial.X
  let v : symmetric ℚ LocalPolynomial 2 :=
    ⟨PiTensorProduct.tprod ℚ (fun _ ↦ x), fun σ ↦ by rw [permute_tprod]; rfl⟩
  let q : symmetric ℚ LocalPolynomial 2 →ₐ[ℚ] ℚ :=
    (evaluateFactors (fun _ ↦ atZeroEvaluation)).comp (symmetric ℚ LocalPolynomial 2).val
  let f : Fin 2 → LocalPolynomial →ₐ[ℚ] RatFunc ℚ :=
    fun i ↦ if i = 0 then transcendentalEvaluation t ht else transcendentalEvaluation t⁻¹ hti
  let p : symmetric ℚ LocalPolynomial 2 →ₐ[ℚ] RatFunc ℚ :=
    (evaluateFactors f).comp (symmetric ℚ LocalPolynomial 2).val
  have hzero : atZeroEvaluation x = 0 := by
    exact (liftEvaluation_polynomial (0 : ℚ) atZero_denominator Polynomial.X).trans
      (Polynomial.aeval_X (R := ℚ) (0 : ℚ))
  have hq : q v = 0 := by
    change evaluateFactors (fun _ ↦ atZeroEvaluation) (PiTensorProduct.tprod ℚ (fun _ ↦ x)) = 0
    simp only [evaluateFactors_tprod, Fin.prod_univ_two, hzero, mul_zero]
  have hp : p v = 1 := by
    change evaluateFactors f (PiTensorProduct.tprod ℚ (fun _ ↦ x)) = 1
    simp [evaluateFactors_tprod, Fin.prod_univ_two, f, transcendentalEvaluation, x,
      liftEvaluation_polynomial, mul_inv_cancel₀ ht0]
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal (RingHom.ker p.toRingHom) (RingHom.ker_ne_top (f := p.toRingHom))
  refine ⟨RingHom.ker q.toRingHom, J, RingHom.ker_isMaximal_of_surjective (f := q.toRingHom)
    (eval_surjective q), hJ, ?_⟩
  intro heq
  have hv : v - 1 ∈ RingHom.ker p.toRingHom := by
    change p (v - 1) = 0
    simp [hp]
  have hh := hle hv
  rw [← heq, RingHom.mem_ker] at hh
  change q (v - 1) = 0 at hh
  simp [hq] at hh

private theorem base_square_one_ideal :
    ∃! I : Ideal (symmetric ℚ ℚ 2), I.IsMaximal := by
  let f := evaluateFactors (k := ℚ) (n := 2) (fun _ ↦ AlgHom.id ℚ ℚ)
  let g : symmetric ℚ ℚ 2 →ₐ[ℚ] ℚ := f.comp (symmetric ℚ ℚ 2).val
  have h (x : Tensor ℚ ℚ 2) : algebraMap ℚ (Tensor ℚ ℚ 2) (f x) = x := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      have ha : PiTensorProduct.tprod ℚ a =
          (∏ i, a i) • (1 : Tensor ℚ ℚ 2) := by
        change PiTensorProduct.tprod ℚ a =
          (∏ i, a i) • PiTensorProduct.tprod ℚ (1 : Fin 2 → ℚ)
        simpa using (PiTensorProduct.tprod ℚ (s := fun _ : Fin 2 ↦ ℚ)).map_smul_univ a 1
      rw [ha]
      simp only [Algebra.smul_def, mul_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    change f x.1 = f y.1 at hxy
    rw [← h x.1, ← h y.1, hxy]
  refine ⟨RingHom.ker g.toRingHom, RingHom.ker_isMaximal_of_surjective (f := g.toRingHom)
    (eval_surjective g), ?_⟩
  intro I hI
  have hbot : RingHom.ker g.toRingHom = ⊥ := by
    ext z
    simp only [RingHom.mem_ker, Submodule.mem_bot]
    exact ⟨fun hz ↦ hg (hz.trans g.map_zero.symm), fun hz ↦ hz ▸ g.map_zero⟩
  refine ((RingHom.ker_isMaximal_of_surjective (f := g.toRingHom) (eval_surjective g)).eq_of_le
    hI.ne_top ?_).symm
  rw [hbot]
  exact bot_le

end

end OMA.S_mo_181084

open OMA.S_mo_181084 in
theorem OMA.solution : type_of% @OMA.S_mo_181084.main := by
  intro k A _ _ _ n _
  exact ⟨lift_maximal_left, atZeroEvaluation, eval_surjective atZeroEvaluation,
    fun _ _ _ _ _ ↦ local_simple_iff, different_square_ideals, base_square_one_ideal⟩

import OMAStatements.S_mo_294146

namespace OMA.Work

open scoped TensorProduct ContDiff Manifold
open Algebra.TensorProduct Ideal RingTheory.Sequence

theorem delta_exists {A K : Type*} [CommRing A] [Algebra ℝ A] [Field K] [Algebra ℝ K]
    (φ : A →ₐ[ℝ] K) (D : A →ₗ[ℝ] K) (hD : ∀ a b, D (a * b) = φ a * D b + φ b * D a) :
    ∃ δ : A ⊗[ℝ] A →ₗ[ℝ] K, (∀ a b, δ (a ⊗ₜ b) = φ a * D b) ∧
      ∀ y z, δ (y * z) = φ (lmul' ℝ y) * δ z + φ (lmul' ℝ z) * δ y := by
  refine ⟨TensorProduct.lift ((LinearMap.mul ℝ K).compl₁₂ φ.toLinearMap D), fun a b => by simp, ?_⟩
  intro y z
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [add_mul, map_add, h1, h2]; ring
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z1 z2 h1 h2 => simp only [mul_add, map_add, h1, h2]; ring
    | tmul c d => simp [hD]; ring

theorem param_smooth (n : ℕ) : ∀ F : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry F) →
    ContDiff ℝ n (fun y => ∫ t in Set.Icc (0:ℝ) 1, F y t) := by
  induction n with
  | zero =>
    intro F hF
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_parametric_integral_of_continuous hF.continuous isCompact_Icc
  | succ n ih =>
    intro F hF
    set F' : ℝ → ℝ → ℝ := fun y t => fderiv ℝ (Function.uncurry F) (y, t) (1, 0) with hF'def
    have hF' : ContDiff ℝ ∞ (Function.uncurry F') := by
      show ContDiff ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry F) (q.1, q.2) (1, 0))
      exact (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hcF : ∀ x, Continuous (F x) := fun x =>
      hF.continuous.comp (continuous_const.prodMk continuous_id)
    have hcF' : ∀ x, Continuous (F' x) := fun x =>
      hF'.continuous.comp (continuous_const.prodMk continuous_id)
    have hder : ∀ y, HasDerivAt (fun y => ∫ t in Set.Icc (0:ℝ) 1, F y t)
        (∫ t in Set.Icc (0:ℝ) 1, F' y t) y := by
      intro y
      obtain ⟨C, hC⟩ := (isCompact_closedBall y 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
        hF'.continuous.continuousOn
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
        (Metric.ball_mem_nhds y one_pos)
        (Filter.Eventually.of_forall fun x => (hcF x).aestronglyMeasurable)
        ((hcF y).integrableOn_Icc) ((hcF' y).aestronglyMeasurable) ?_
        (continuous_const.integrableOn_Icc) ?_).2
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun t ht x hx => ?_
        exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, ht⟩
      · refine Filter.Eventually.of_forall fun t x _ => ?_
        have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
          (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
        exact h1.comp_hasDerivAt x h2
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hder y).differentiableAt, by simp, ?_⟩
    have : deriv (fun y => ∫ t in Set.Icc (0:ℝ) 1, F y t) = fun y => ∫ t in Set.Icc (0:ℝ) 1, F' y t :=
      funext fun y => (hder y).deriv
    rw [this]; exact ih F' hF'

theorem hadamard_real (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (p : ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ y, G y - G p = (y - p) * h y := by
  have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  refine ⟨fun y => ∫ t in Set.Icc (0:ℝ) 1, deriv G (p + t * (y - p)), ?_, ?_⟩
  · rw [contDiff_infty]
    intro n
    apply param_smooth n (fun y t => deriv G (p + t * (y - p)))
    show ContDiff ℝ ∞ (fun q : ℝ × ℝ => deriv G (p + q.2 * (q.1 - p)))
    exact hG'.comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  · intro y
    by_cases hy : y = p
    · subst hy; simp
    have hc : y - p ≠ 0 := sub_ne_zero.mpr hy
    have e1 : ∫ t in Set.Icc (0:ℝ) 1, deriv G (p + t * (y - p)) =
        ∫ t in (0:ℝ)..1, deriv G ((y - p) * t + p) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
      congr 1; funext t; ring_nf
    show G y - G p = (y - p) * ∫ t in Set.Icc (0:ℝ) 1, deriv G (p + t * (y - p))
    rw [e1, intervalIntegral.integral_comp_mul_add (fun x => deriv G x) hc p]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (hG.differentiable (by simp)).differentiableAt)
      (hG'.continuous.intervalIntegrable _ _)]
    field_simp

theorem poly_sin_analytic (P : MvPolynomial (Fin 2) ℝ) :
    AnalyticOnNhd ℝ (fun x => MvPolynomial.eval ![x, Real.sin x] P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · simpa using hp.mul analyticOnNhd_id
    · simpa using hp.mul Real.analyticOnNhd_sin

theorem poly_one_var_zero (c : MvPolynomial (Fin 1) ℝ)
    (h : ∀ θ : ℝ, MvPolynomial.eval ![Real.sin θ] c = 0) : c = 0 := by
  set q := Polynomial.map (MvPolynomial.eval (![] : Fin 0 → ℝ)) (MvPolynomial.finSuccEquiv ℝ 0 c)
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (show (-1:ℝ) < 1 by norm_num)).mono ?_
    intro s hs
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, q]
    rw [← MvPolynomial.eval_eq_eval_mv_eval']
    have := h (Real.arcsin s)
    rw [Real.sin_arcsin hs.1 hs.2] at this
    exact this
  have hinj : Function.Injective (MvPolynomial.eval (![] : Fin 0 → ℝ)) := by
    intro a b hab
    rw [MvPolynomial.eq_C_of_isEmpty a, MvPolynomial.eq_C_of_isEmpty b] at hab ⊢
    simp only [MvPolynomial.eval_C] at hab
    rw [hab]
  have : MvPolynomial.finSuccEquiv ℝ 0 c = 0 := by
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_zero]; exact hq
  exact (MvPolynomial.finSuccEquiv ℝ 0).injective (by rw [this, map_zero])

theorem poly_sin_zero (P : MvPolynomial (Fin 2) ℝ) (S : Set ℕ) (hS : ¬ S.Finite)
    (h : ∀ n ∈ S, MvPolynomial.eval ![1 / ((n : ℝ) + 3), Real.sin (1 / ((n : ℝ) + 3))] P = 0) :
    P = 0 := by
  set Q : ℝ → ℝ := fun x => MvPolynomial.eval ![x, Real.sin x] P with hQ
  have hfreq : ∃ᶠ z in nhdsWithin (0:ℝ) {0}ᶜ, Q z = 0 := by
    have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 3)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n => ?_)
      · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h3 := (Filter.tendsto_add_atTop_iff_nat 2).mpr this
        refine h3.congr fun n => ?_
        push_cast; ring_nf
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
    have hS' : ∃ᶠ n in Filter.atTop, n ∈ S := Nat.frequently_atTop_iff_infinite.mpr hS
    exact ht.frequently (hS'.mono fun n hn => h n hn)
  have hzero : ∀ x, Q x = 0 := fun x =>
    (poly_sin_analytic P).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ x)
  have hP1 : ∀ θ : ℝ, Polynomial.map (MvPolynomial.eval ![Real.sin θ])
      (MvPolynomial.finSuccEquiv ℝ 1 P) = 0 := by
    intro θ
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Function.Injective (fun k : ℕ => θ + (k : ℝ) * (2 * Real.pi)) := by
      intro a b hab
      simp only [add_right_inj, mul_eq_mul_right_iff, Nat.cast_inj] at hab
      rcases hab with hab | hab
      · exact hab
      · exact absurd hab (by positivity)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [← MvPolynomial.eval_eq_eval_mv_eval']
    have := hzero (θ + (k : ℝ) * (2 * Real.pi))
    simp only [hQ, Real.sin_periodic.nat_mul k θ] at this
    exact this
  have hc : ∀ i, (MvPolynomial.finSuccEquiv ℝ 1 P).coeff i = 0 := by
    intro i
    apply poly_one_var_zero
    intro θ
    have := congrArg (fun r => Polynomial.coeff r i) (hP1 θ)
    simpa [Polynomial.coeff_map] using this
  have : MvPolynomial.finSuccEquiv ℝ 1 P = 0 := Polynomial.ext fun i => by simp [hc i]
  exact (MvPolynomial.finSuccEquiv ℝ 1).injective (by rw [this, map_zero])

theorem exists_derivation {K : Type*} [Field K] [Algebra ℝ K] (a b : K)
    (h : AlgebraicIndependent ℝ ![a, b]) : ∃ Δ : Derivation ℝ K K, Δ a = 0 ∧ Δ b = 1 := by
  classical
  have hab : a ≠ b := fun e => by
    have := h.injective (a₁ := 0) (a₂ := 1) (by simp [e])
    exact absurd this (by decide)
  have hind : AlgebraicIndepOn ℝ id ({a, b} : Set K) := by
    have := h.to_subtype_range
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at this
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hind
  set x : t → K := (↑) with hx
  have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial t ℝ →ₐ[ℝ] K) :=
    algebraicIndependent_iff_injective_aeval.1 ht.1
  let iR : Algebra (MvPolynomial t ℝ) K := (MvPolynomial.aeval x).toRingHom.toAlgebra
  let iF : Algebra (FractionRing (MvPolynomial t ℝ)) K :=
    (IsFractionRing.lift (K := FractionRing (MvPolynomial t ℝ)) hinj).toAlgebra
  have : IsScalarTower (MvPolynomial t ℝ) (FractionRing (MvPolynomial t ℝ)) K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hinj r).symm
  have : IsScalarTower ℝ (MvPolynomial t ℝ) K :=
    IsScalarTower.of_algebraMap_eq fun c => (MvPolynomial.aeval_C x c).symm
  have hRK : ∀ r, algebraMap (MvPolynomial t ℝ) K r = MvPolynomial.aeval x r := fun _ => rfl
  have hAlgR : Algebra.IsAlgebraic (MvPolynomial t ℝ) K := by
    have := ht.isAlgebraic
    refine Algebra.IsAlgebraic.ringHom_of_comp_eq
      (f := ((ht.1.aevalEquiv.symm : Algebra.adjoin ℝ (Set.range x) ≃ₐ[ℝ] MvPolynomial t ℝ) :
        Algebra.adjoin ℝ (Set.range x) →+* MvPolynomial t ℝ))
      (g := RingHom.id K) (fun u v huv => ht.1.aevalEquiv.symm.injective huv)
      Function.surjective_id ?_
    ext y
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hRK]
    have := ht.1.algebraMap_aevalEquiv (ht.1.aevalEquiv.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t ℝ)) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective (MvPolynomial t ℝ) (FractionRing (MvPolynomial t ℝ)))
  have : CharZero (FractionRing (MvPolynomial t ℝ)) :=
    charZero_of_injective_algebraMap (algebraMap ℝ (FractionRing (MvPolynomial t ℝ))).injective
  have : Algebra.IsSeparable (FractionRing (MvPolynomial t ℝ)) K := inferInstance
  have : Algebra.FormallyEtale (FractionRing (MvPolynomial t ℝ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale (MvPolynomial t ℝ) (FractionRing (MvPolynomial t ℝ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (MvPolynomial t ℝ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial t ℝ) (FractionRing (MvPolynomial t ℝ)) K
  let d : Derivation ℝ (MvPolynomial t ℝ) K :=
    MvPolynomial.mkDerivation ℝ (fun i => if (i : K) = b then 1 else 0)
  let f : Ω[MvPolynomial t ℝ⁄ℝ] →ₗ[MvPolynomial t ℝ] K := d.liftKaehlerDifferential
  let g : K ⊗[MvPolynomial t ℝ] Ω[MvPolynomial t ℝ⁄ℝ] →ₗ[K] K := f.liftBaseChange K
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℝ (MvPolynomial t ℝ) K
  let Δ : Derivation ℝ K K := (g.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D ℝ K)
  have key : ∀ r, Δ (algebraMap (MvPolynomial t ℝ) K r) = d r := by
    intro r
    show g (e.symm (KaehlerDifferential.D ℝ K (algebraMap _ K r))) = d r
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    show f.liftBaseChange K (1 ⊗ₜ KaehlerDifferential.D ℝ _ r) = d r
    rw [LinearMap.liftBaseChange_one_tmul]
    exact d.liftKaehlerDifferential_comp_D r
  have hXa : algebraMap (MvPolynomial t ℝ) K (MvPolynomial.X ⟨a, hst (by simp)⟩) = a :=
    MvPolynomial.aeval_X _ _
  have hXb : algebraMap (MvPolynomial t ℝ) K (MvPolynomial.X ⟨b, hst (by simp)⟩) = b :=
    MvPolynomial.aeval_X _ _
  refine ⟨Δ, ?_, ?_⟩
  · rw [← hXa, key]; simp [d, MvPolynomial.mkDerivation_X, hab]
  · rw [← hXb, key]; simp [d, MvPolynomial.mkDerivation_X]

theorem core {A K L : Type*} [CommRing A] [Algebra ℝ A] [Field K] [Algebra ℝ K]
    (m : Ideal A) [hm : m.IsMaximal] (φ : A →ₐ[ℝ] K) (hφ : ∀ a, φ a = 0 → a ∈ m)
    (D : A →ₗ[ℝ] K) (hD : ∀ a b, D (a * b) = φ a * D b + φ b * D a)
    (x f : A) (hx : x ∈ m) (hDx : D x = 0) (hDf : D f ≠ 0)
    (had : ∀ g : A, ∃ u h : A, u ∉ m ∧ ∃ c : ℝ, u * (g - algebraMap ℝ A c) = x * h)
    [CommRing L] [Algebra (A ⊗[ℝ] A) L]
    [IsLocalization.AtPrime L (Ideal.comap (lmul' ℝ (S := A)).toRingHom m)]
    (J : Ideal L) (hFG : J.FG)
    (hJ1 : ∀ z ∈ J, ∃ y : A ⊗[ℝ] A, lmul' ℝ y = 0 ∧
      ∃ s ∈ (Ideal.comap (lmul' ℝ (S := A)).toRingHom m).primeCompl, z * algebraMap _ L s = algebraMap _ L y)
    (hJ2 : ∀ y : A ⊗[ℝ] A, lmul' ℝ y = 0 → algebraMap _ L y ∈ J) : False := by
  set P := Ideal.comap (lmul' ℝ (S := A)).toRingHom m with hP
  have : P.IsPrime := Ideal.comap_isPrime _ m
  have : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L P
  have memP : ∀ y, y ∈ P ↔ lmul' ℝ y ∈ m := fun y => Iff.rfl
  have unitL : ∀ s ∈ P.primeCompl, IsUnit (algebraMap _ L s) := fun s hs =>
    IsLocalization.map_units L (⟨s, hs⟩ : P.primeCompl)
  set ξ : A ⊗[ℝ] A := 1 ⊗ₜ x - x ⊗ₜ 1 with hξ
  set T : Ideal L := Ideal.span {algebraMap _ L ξ} ⊔ IsLocalRing.maximalIdeal L • J with hT
  -- generators
  have gen : ∀ g : A, algebraMap _ L ((1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A)) ∈ T := by
    intro g
    obtain ⟨u, h, hu, c, hc⟩ := had g
    have hug : u * g = x * h + c • u := by
      rw [Algebra.smul_def]; linear_combination hc
    have key : (u ⊗ₜ[ℝ] u) * ((1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A)) =
        ξ * (u ⊗ₜ h) + (x ⊗ₜ 1) * (u ⊗ₜ h - h ⊗ₜ u) := by
      simp only [hξ, mul_sub, sub_mul, tmul_mul_tmul, mul_one, one_mul]
      rw [hug, TensorProduct.tmul_add, TensorProduct.add_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      abel
    have huu : u ⊗ₜ[ℝ] u ∈ P.primeCompl := by
      intro hmem
      have hmem : u ⊗ₜ[ℝ] u ∈ P := hmem
      rw [memP, lmul'_apply_tmul] at hmem
      exact hu ((hm.isPrime.mem_or_mem hmem).elim id id)
    obtain ⟨v, hv⟩ := (unitL _ huu).exists_left_inv
    have : algebraMap _ L ((1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A)) =
        v * (algebraMap _ L ξ * algebraMap _ L (u ⊗ₜ[ℝ] h) +
          algebraMap _ L (x ⊗ₜ[ℝ] (1 : A)) * algebraMap _ L (u ⊗ₜ[ℝ] h - h ⊗ₜ[ℝ] u)) := by
      rw [← map_mul, ← map_mul, ← map_add, ← key, map_mul, ← mul_assoc, hv, one_mul]
    rw [this]
    refine T.mul_mem_left _ (T.add_mem ?_ ?_)
    · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · refine Ideal.mem_sup_right (Submodule.smul_mem_smul ?_ (hJ2 _ ?_))
      · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
        apply Ideal.mem_map_of_mem
        rw [memP, lmul'_apply_tmul, mul_one]; exact hx
      · simp [mul_comm]
  have hJT : J ≤ T := by
    intro z hz
    obtain ⟨y, hy, s, hs, hzs⟩ := hJ1 z hz
    have hyK : y ∈ KaehlerDifferential.ideal ℝ A := hy
    rw [← KaehlerDifferential.span_range_eq_ideal] at hyK
    have : algebraMap _ L y ∈ T := by
      have hle : Ideal.span (Set.range fun s : A => (1 : A) ⊗ₜ[ℝ] s - s ⊗ₜ[ℝ] (1 : A)) ≤
          T.comap (algebraMap _ L) := by
        rw [Ideal.span_le]; rintro _ ⟨g, rfl⟩; exact gen g
      exact hle hyK
    obtain ⟨w, hw⟩ := (unitL _ hs).exists_right_inv
    have : z = algebraMap _ L y * w := by rw [← hzs, mul_assoc, hw, mul_one]
    rw [this]; exact T.mul_mem_right _ (by assumption)
  have hJξ : J ≤ Ideal.span {algebraMap _ L ξ} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hFG ?_ hJT
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  -- now f
  set η : A ⊗[ℝ] A := 1 ⊗ₜ f - f ⊗ₜ 1 with hη
  have hη0 : lmul' ℝ η = 0 := by simp [hη]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hJξ (hJ2 η hη0))
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj P.primeCompl w
  have h1 : algebraMap _ L (c * ξ) = algebraMap _ L (η * s) := by
    simp only at hcs
    rw [map_mul, map_mul, ← hcs, ← hw]; ring
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).mp h1
  obtain ⟨δ, hδt, hδ⟩ := delta_exists φ D hD
  have hD1 : D 1 = 0 := by
    have := hD 1 1; simp at this; linear_combination this
  have hδξ : δ ξ = 0 := by simp [hξ, hδt, hDx, hD1]
  have hδη : δ η = D f := by simp [hη, hδt, hD1]
  have hμξ : lmul' ℝ ξ = 0 := by simp [hξ]
  have := congrArg δ ht
  rw [hδ, hδ, hδ, hδ] at this
  simp only [map_mul, hμξ, hη0, hδξ, hδη, map_zero, mul_zero, zero_mul, add_zero, zero_add] at this
  have ht' : φ (lmul' ℝ (t : A ⊗[ℝ] A)) ≠ 0 := fun h0 => t.2 (hφ _ h0)
  have hs' : φ (lmul' ℝ (s : A ⊗[ℝ] A)) ≠ 0 := fun h0 => s.2 (hφ _ h0)
  exact hDf (by
    have := this.symm
    simpa [ht', hs'] using this)

theorem main_abstract {A K : Type*} [CommRing A] [Algebra ℝ A] [Field K] [Algebra ℝ K]
    (m : Ideal A) [hm : m.IsMaximal] (φ : A →ₐ[ℝ] K) (hφ : ∀ a, φ a = 0 → a ∈ m)
    (D : A →ₗ[ℝ] K) (hD : ∀ a b, D (a * b) = φ a * D b + φ b * D a)
    (x f : A) (hx : x ∈ m) (hDx : D x = 0) (hDf : D f ≠ 0)
    (had : ∀ g : A, ∃ u h : A, u ∉ m ∧ ∃ c : ℝ, u * (g - algebraMap ℝ A c) = x * h) :
    ¬ OMA.S_mo_294146.IsLodaySmooth ℝ A := by
  intro H
  have H' := @H m hm
  dsimp only at H'
  obtain ⟨rs, -, hrs⟩ := H'
  set μ : A ⊗[ℝ] A →+* A := (lmul' ℝ (S := A)).toRingHom with hμ
  set P := Ideal.comap μ m with hP
  have hle : P.primeCompl ≤ Submonoid.comap μ m.primeCompl := fun x hx => by
    rw [Submonoid.mem_comap, mem_primeCompl_iff]
    rw [mem_primeCompl_iff, mem_comap] at hx
    exact hx
  set ψ := IsLocalization.map (S := Localization P.primeCompl) (Localization m.primeCompl) μ hle
    with hψdef
  have hψ : ∀ y, ψ (algebraMap _ (Localization P.primeCompl) y) =
      algebraMap A (Localization m.primeCompl) (lmul' ℝ y) := fun y =>
    IsLocalization.map_eq hle y
  refine core m φ hφ D hD x f hx hDx hDf had (L := Localization P.primeCompl)
    (RingHom.ker ψ) ?_ ?_ ?_
  · have hrs' : ofList rs = RingHom.ker ψ := hrs
    classical
    rw [← hrs']; exact ⟨rs.toFinset, by rw [Ideal.ofList]; congr 1; ext; exact List.mem_toFinset⟩
  · intro z hz
    rw [RingHom.mem_ker] at hz
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj P.primeCompl z
    simp only at hys
    have h1 := congrArg ψ hys
    rw [map_mul, hz, zero_mul, hψ] at h1
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp h1.symm
    have htP : ((t : A) ⊗ₜ[ℝ] (1 : A)) ∈ P.primeCompl := by
      intro hmem
      have hmem : ((t : A) ⊗ₜ[ℝ] (1 : A)) ∈ P := hmem
      rw [hP, Ideal.mem_comap, hμ] at hmem
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lmul'_apply_tmul, mul_one] at hmem
      exact t.2 hmem
    refine ⟨((t : A) ⊗ₜ[ℝ] (1 : A)) * y, ?_, ((t : A) ⊗ₜ[ℝ] (1 : A)) * s,
      P.primeCompl.mul_mem htP s.2, ?_⟩
    · rw [map_mul, lmul'_apply_tmul, mul_one, ht]
    · rw [map_mul, map_mul, ← hys]; ring
  · intro y hy
    rw [RingHom.mem_ker, hψ, hy, map_zero]

/-! ## The manifold [0,1] -/

noncomputable def II : ModelWithCorners ℝ ℝ (Set.Icc (0:ℝ) 1) where
  toFun := Subtype.val
  invFun := Set.projIcc 0 1 zero_le_one
  source := Set.univ
  target := Set.Icc 0 1
  map_source' := fun x _ => x.2
  map_target' := fun _ _ => trivial
  left_inv' := fun x _ => Set.projIcc_val zero_le_one x
  right_inv' := fun y hy => by simp [Set.projIcc_of_mem _ hy]
  source_eq := rfl
  convex_range' := by
    rw [dif_pos (inferInstance : IsRCLikeNormedField ℝ), Subtype.range_coe]
    exact (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).convex_isRCLikeNormedField
  nonempty_interior' := by
    rw [Subtype.range_coe, interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_projIcc

theorem II_coe : (II : Set.Icc (0:ℝ) 1 → ℝ) = Subtype.val := rfl
theorem II_symm_coe : (II.symm : ℝ → Set.Icc (0:ℝ) 1) = Set.projIcc 0 1 zero_le_one := rfl
theorem II_range : Set.range II = Set.Icc (0:ℝ) 1 := by rw [II_coe, Subtype.range_coe]

abbrev AA := C^∞⟮II, Set.Icc (0:ℝ) 1; ℝ⟯

noncomputable def pp : Set.Icc (0:ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩

noncomputable def mm : Ideal AA := RingHom.ker (ContMDiffMap.evalRingHom (I := II) (I' := 𝓘(ℝ, ℝ)) (n := ∞) pp)

instance mm_max : mm.IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective _ ?_
  intro r
  exact ⟨algebraMap ℝ AA r, by simp [ContMDiffMap.evalRingHom, Algebra.algebraMap_eq_smul_one]⟩

theorem mem_mm (a : AA) : a ∈ mm ↔ a pp = 0 := by
  simp [mm, ContMDiffMap.evalRingHom]

theorem smooth_of_real (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContMDiff II 𝓘(ℝ, ℝ) ∞ (fun y : Set.Icc (0:ℝ) 1 => F y) :=
  hF.comp_contMDiff II.contMDiff

noncomputable def ofReal (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) : AA := ⟨_, smooth_of_real F hF⟩

theorem ofReal_apply (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (y) : ofReal F hF y = F y := rfl

theorem contDiffOn_of_AA (g : AA) :
    ContDiffOn ℝ ∞ (fun t => g (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) := by
  have h1 := g.contMDiff.comp_contMDiffOn (II.contMDiffOn_symm (n := ∞))
  rw [II_range] at h1
  exact contMDiffOn_iff_contDiffOn.mp h1

noncomputable def xx : AA := ofReal (fun t => t - 1/2) (contDiff_id.sub contDiff_const)

theorem had_mfd (g : AA) : ∃ u h : AA, u ∉ mm ∧ ∃ c : ℝ, u * (g - algebraMap ℝ AA c) = xx * h := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  set c := g pp with hc
  let G : ℝ → ℝ := fun t => b t * (g (Set.projIcc 0 1 zero_le_one t) - c)
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
    · have : ContDiffAt ℝ ∞ (fun t => g (Set.projIcc 0 1 zero_le_one t)) t :=
        (contDiffOn_of_AA g).contDiffAt (Icc_mem_nhds ht.1 ht.2)
      exact b.contDiff.contDiffAt.mul (this.sub contDiffAt_const)
    · have hts : t ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        apply ht
        rw [Metric.mem_closedBall, Real.dist_eq] at h
        have := abs_le.mp h
        constructor <;> linarith [this.1, this.2]
      have hz : (b : ℝ → ℝ) =ᶠ[nhds t] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hz.mono fun s hs => by simp [G, hs])
  obtain ⟨h, hh, hGh⟩ := hadamard_real G hG (1/2)
  have hb1 : b (1/2) = 1 := b.one_of_mem_closedBall (by simp; norm_num)
  have hpp : Set.projIcc 0 1 zero_le_one (1/2 : ℝ) = pp := Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩
  have hG0 : G (1/2) = 0 := by simp only [G, hpp, hc, sub_self, mul_zero]
  refine ⟨ofReal b b.contDiff, ofReal h hh, ?_, c, ?_⟩
  · rw [mem_mm]
    show b ((pp : Set.Icc (0:ℝ) 1) : ℝ) ≠ 0
    rw [show ((pp : Set.Icc (0:ℝ) 1) : ℝ) = 1/2 from rfl, hb1]; norm_num
  · ext y
    have := hGh y
    rw [hG0, sub_zero] at this
    simp only [G, Set.projIcc_val] at this
    simp [xx, ofReal_apply, Algebra.algebraMap_eq_smul_one, this]

/-! ## The ultrapower field -/

def KK : Type := Filter.Germ ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ℝ

noncomputable instance : Field KK :=
  inferInstanceAs (Field (Filter.Germ ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ℝ))

noncomputable def KK.ofSeq : (ℕ → ℝ) →+* KK :=
  Filter.Germ.coeRingHom ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

noncomputable instance : Algebra ℝ KK :=
  RingHom.toAlgebra (KK.ofSeq.comp (Pi.constRingHom ℕ ℝ))

theorem KK.algebraMap_eq (r : ℝ) : algebraMap ℝ KK r = KK.ofSeq (fun _ => r) := rfl

noncomputable def KK.ofSeqA : (ℕ → ℝ) →ₐ[ℝ] KK :=
  { toRingHom := KK.ofSeq
    commutes' := fun _ => rfl }

theorem KK.ofSeq_eq_zero (f : ℕ → ℝ) :
    KK.ofSeq f = 0 ↔ {n | f n = 0} ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
  rw [← map_zero KK.ofSeq]
  exact Filter.Germ.coe_eq

theorem aeval_ofSeq (u v : ℕ → ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![KK.ofSeq u, KK.ofSeq v] P =
      KK.ofSeq (fun n => MvPolynomial.eval ![u n, v n] P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [KK.algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, hp, hq, ← map_add]; congr 1; funext n; simp
  | mul_X p i hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X]
    fin_cases i
    · show KK.ofSeq _ * KK.ofSeq u = _
      rw [← map_mul]; congr 1; funext n; simp
    · show KK.ofSeq _ * KK.ofSeq v = _
      rw [← map_mul]; congr 1; funext n; simp

theorem indep_pair : AlgebraicIndependent ℝ
    ![KK.ofSeq (fun n => 1 / ((n : ℝ) + 3)), KK.ofSeq (fun n => Real.sin (1 / ((n : ℝ) + 3)))] := by
  rw [algebraicIndependent_iff]
  intro P hP
  rw [aeval_ofSeq, KK.ofSeq_eq_zero] at hP
  refine poly_sin_zero P _ ?_ (fun n hn => hn)
  intro hfin
  exact Filter.notMem_hyperfilter_of_finite hfin hP

/-! ## Evaluation along a sequence -/

noncomputable def ptn (n : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨1/2 + 1/((n:ℝ)+3), by positivity, by
    have : 1/((n:ℝ)+3) ≤ 1/3 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith⟩

theorem ptn_val (n : ℕ) : ((ptn n : Set.Icc (0:ℝ) 1) : ℝ) = 1/2 + 1/((n:ℝ)+3) := rfl

theorem tendsto_ptn : Filter.Tendsto ptn Filter.atTop (nhds pp) := by
  rw [tendsto_subtype_rng]
  have h1 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+3)) Filter.atTop (nhds 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := (Filter.tendsto_add_atTop_iff_nat 2).mpr this
    refine h3.congr fun n => ?_
    push_cast; ring_nf
  have := (tendsto_const_nhds (x := (1/2 : ℝ))).add h1
  rw [add_zero] at this
  exact this

noncomputable def φφ : AA →ₐ[ℝ] KK :=
  { toRingHom := KK.ofSeq.comp (RingHom.pi fun n => ContMDiffMap.evalRingHom (ptn n))
    commutes' := fun r => by
      show KK.ofSeq _ = KK.ofSeq _
      congr 1 }

theorem φφ_apply (a : AA) : φφ a = KK.ofSeq (fun n => a (ptn n)) := rfl

theorem hφφ (a : AA) (ha : φφ a = 0) : a ∈ mm := by
  rw [mem_mm]
  by_contra hne
  rw [φφ_apply, KK.ofSeq_eq_zero] at ha
  have hc : Filter.Tendsto (fun n => a (ptn n)) Filter.atTop (nhds (a pp)) :=
    (a.contMDiff.continuous.tendsto pp).comp tendsto_ptn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc.eventually_ne hne)
  have hfin : {n | a (ptn n) = 0}.Finite :=
    (Set.finite_lt_nat N).subset fun n hn => by
      by_contra h; exact hN n (not_lt.mp h) hn
  exact Filter.notMem_hyperfilter_of_finite hfin ha

noncomputable def ff : AA := ofReal (fun t => Real.sin (t - 1/2)) (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))

theorem φφ_xx : φφ xx = KK.ofSeq (fun n => 1 / ((n : ℝ) + 3)) := by
  rw [φφ_apply]; congr 1; funext n; simp [xx, ofReal_apply, ptn_val]

theorem φφ_ff : φφ ff = KK.ofSeq (fun n => Real.sin (1 / ((n : ℝ) + 3))) := by
  rw [φφ_apply]; congr 1; funext n; simp [ff, ofReal_apply, ptn_val]

theorem not_smooth : ¬ OMA.S_mo_294146.IsLodaySmooth ℝ AA := by
  obtain ⟨Δ, hΔa, hΔb⟩ := exists_derivation _ _ indep_pair
  refine main_abstract mm φφ hφφ (Δ.toLinearMap.comp φφ.toLinearMap) ?_ xx ff ?_ ?_ ?_ had_mfd
  · intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  · rw [mem_mm]; simp [xx, ofReal_apply, pp]
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Derivation.coeFn_coe, φφ_xx, hΔa]
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Derivation.coeFn_coe, φφ_ff, hΔb]
    exact one_ne_zero

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294146.main) := by
  intro H
  exact OMA.Work.not_smooth (@H ℝ (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) _ _ _ _ _ _ OMA.Work.II _ _)

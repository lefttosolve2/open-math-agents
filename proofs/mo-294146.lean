import OMAStatements.S_mo_294146

-- Problem: Is the algebra of smooth functions on a compact manifold smooth in the sense of Loday?
-- Upstream: statements/mo-294146.lean (declaration OMA.S_mo_294146.main)
-- Answer: no. For M = [0,1] and the point 1/2 the kernel of the localized multiplication map is
-- not finitely generated, so no finite sequence (regular or not) generates it.
-- Outline: (1) local Hadamard lemma: the kernel J satisfies J <= (xi) + P J with
-- xi = 1 (x) x - x (x) 1; (2) if J were finitely generated, Nakayama gives J = (xi);
-- (3) then every derivation D into a field with D x = 0 has D f = 0 for all f;
-- (4) evaluation along the points 1/2 + 1/(n+3) into the field of germs along the hyperfilter
-- sends x and exp (x) to an algebraically independent pair, and in characteristic zero
-- a derivation of that field kills the first and not the second. Contradiction.

open scoped ContDiff Manifold
open Algebra.TensorProduct Ideal RingTheory.Sequence
open scoped TensorProduct Polynomial
open Filter Topology MeasureTheory

namespace OMA.P_mo_294146

/-- Abstract core: with a derivation into a field that kills a local coordinate `x` but not `f`,
the kernel of the localized multiplication map is not finitely generated. -/
theorem ker_not_fg {A : Type*} [CommRing A] [Algebra ℝ A] (m : Ideal A) [m.IsMaximal]
    {K : Type*} [Field K] [Algebra ℝ K] [Algebra A K] [IsScalarTower ℝ A K]
    (hφ : ∀ u : A, u ∉ m → algebraMap A K u ≠ 0)
    (x f : A) (hxm : x ∈ m) (D : Derivation ℝ A K) (hDx : D x = 0) (hDf : D f ≠ 0)
    (had : ∀ g : A, ∃ u h : A, ∃ c : ℝ, u ∉ m ∧ u * (g - algebraMap ℝ A c) = x * h)
    (hP : (Ideal.comap (lmul' ℝ (S := A)).toRingHom m).primeCompl ≤
      Submonoid.comap (lmul' ℝ (S := A)).toRingHom m.primeCompl) :
    ¬ (RingHom.ker (IsLocalization.map (Localization m.primeCompl)
        (lmul' ℝ (S := A)).toRingHom hP :
        Localization (Ideal.comap (lmul' ℝ (S := A)).toRingHom m).primeCompl →+*
          Localization m.primeCompl)).FG := by
  intro hfg
  set μ : A ⊗[ℝ] A →+* A := (lmul' ℝ (S := A)).toRingHom with hμ
  set P := Ideal.comap μ m with hPdef
  set L := Localization P.primeCompl
  set F : Localization P.primeCompl →+* Localization m.primeCompl :=
    IsLocalization.map (Localization m.primeCompl) μ hP with hF
  set J := RingHom.ker F with hJ
  have hμt : ∀ a b : A, μ (a ⊗ₜ[ℝ] b) = a * b := fun a b => by simp [hμ]
  -- images of elements of ker μ lie in J
  have hJ_of : ∀ y : A ⊗[ℝ] A, μ y = 0 → algebraMap (A ⊗[ℝ] A) L y ∈ J := by
    intro y hy
    rw [hJ, RingHom.mem_ker, hF, IsLocalization.map_eq, hy, map_zero]
  let ξ : L := algebraMap (A ⊗[ℝ] A) L ((1 : A) ⊗ₜ[ℝ] x - x ⊗ₜ[ℝ] (1 : A))
  let N : Ideal L := Ideal.span {ξ} ⊔ (IsLocalRing.maximalIdeal L) • J
  -- generators of ker μ map into N
  have hgen : ∀ g : A, algebraMap (A ⊗[ℝ] A) L ((1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A)) ∈ N := by
    intro g
    obtain ⟨u, h, c, hu, e⟩ := had g
    have hc : (1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A) =
        (1 : A) ⊗ₜ[ℝ] (g - algebraMap ℝ A c) - (g - algebraMap ℝ A c) ⊗ₜ[ℝ] (1 : A) := by
      rw [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
      have : (1 : A) ⊗ₜ[ℝ] (algebraMap ℝ A c) = (algebraMap ℝ A c) ⊗ₜ[ℝ] (1 : A) := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [this]; abel
    have key : (u ⊗ₜ[ℝ] u) * ((1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A)) =
        ((1 : A) ⊗ₜ[ℝ] x - x ⊗ₜ[ℝ] (1 : A)) * (u ⊗ₜ[ℝ] h) +
          (x ⊗ₜ[ℝ] (1 : A)) * (u ⊗ₜ[ℝ] h - h ⊗ₜ[ℝ] u) := by
      rw [hc]
      generalize g - algebraMap ℝ A c = g₀ at e ⊢
      simp only [mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, mul_comm x u, mul_comm x h]
      abel
    have hunit : IsUnit (algebraMap (A ⊗[ℝ] A) L (u ⊗ₜ[ℝ] u)) := by
      apply IsLocalization.map_units L (⟨u ⊗ₜ[ℝ] u, ?_⟩ : P.primeCompl)
      rw [Ideal.mem_primeCompl_iff, hPdef, Ideal.mem_comap, hμt]
      exact fun h => hu ((Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim id id)
    have h1 : algebraMap (A ⊗[ℝ] A) L ((u ⊗ₜ[ℝ] u) * ((1 : A) ⊗ₜ[ℝ] g - g ⊗ₜ[ℝ] (1 : A))) ∈ N := by
      rw [key, map_add, map_mul, map_mul]
      refine N.add_mem ?_ ?_
      · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ξ))
      · refine Ideal.mem_sup_right ?_
        rw [← smul_eq_mul]
        refine Submodule.smul_mem_smul ?_ ?_
        · rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L P]
          rw [hPdef, Ideal.mem_comap, hμt, mul_one]; exact hxm
        · apply hJ_of
          rw [map_sub, hμt, hμt, mul_comm, sub_self]
    rw [map_mul] at h1
    exact (Ideal.unit_mul_mem_iff_mem N hunit).mp h1
  have hJN : J ≤ N := by
    intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
    rw [hJ, RingHom.mem_ker, hF, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨u, hu⟩ := hz
    have ha' : μ (((u : A) ⊗ₜ[ℝ] (1 : A)) * a) = 0 := by rw [map_mul, hμt, mul_one]; exact hu
    have hle : KaehlerDifferential.ideal ℝ A ≤ Ideal.comap (algebraMap (A ⊗[ℝ] A) L) N := by
      rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
      rintro _ ⟨g, rfl⟩
      exact hgen g
    have hin : algebraMap (A ⊗[ℝ] A) L (((u : A) ⊗ₜ[ℝ] (1 : A)) * a) ∈ N := hle ha'
    have hunit : IsUnit (algebraMap (A ⊗[ℝ] A) L ((u : A) ⊗ₜ[ℝ] (1 : A))) := by
      apply IsLocalization.map_units L (⟨(u : A) ⊗ₜ[ℝ] (1 : A), ?_⟩ : P.primeCompl)
      rw [Ideal.mem_primeCompl_iff, hPdef, Ideal.mem_comap, hμt, mul_one]; exact u.2
    rw [map_mul, Ideal.unit_mul_mem_iff_mem N hunit] at hin
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact N.mul_mem_right _ hin
  have hJle : J ≤ Ideal.span {ξ} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg ?_ hJN
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hz : algebraMap (A ⊗[ℝ] A) L ((1 : A) ⊗ₜ[ℝ] f - f ⊗ₜ[ℝ] (1 : A)) ∈ Ideal.span {ξ} :=
    hJle (hJ_of _ (by rw [map_sub, hμt, hμt, mul_comm, sub_self]))
  rw [Ideal.mem_span_singleton'] at hz
  obtain ⟨c', hc'⟩ := hz
  obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl c'
  have h2 : algebraMap (A ⊗[ℝ] A) L (c * ((1 : A) ⊗ₜ[ℝ] x - x ⊗ₜ[ℝ] (1 : A))) =
      algebraMap (A ⊗[ℝ] A) L ((s : A ⊗[ℝ] A) * ((1 : A) ⊗ₜ[ℝ] f - f ⊗ₜ[ℝ] (1 : A))) := by
    rw [map_mul, map_mul, ← hc', ← mul_assoc, IsLocalization.mk'_spec']
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).mp h2
  have h3 := congrArg D.tensorProductTo ht
  simp only [Derivation.tensorProductTo_mul, Derivation.tensorProductTo_tmul, map_sub, hDx,
    Derivation.map_one_eq_zero, smul_zero, sub_zero, sub_self, zero_smul, add_zero,
    lmul'_apply_tmul, one_mul, mul_one, one_smul, mul_comm f 1, map_mul, mul_zero] at h3
  have ht' : μ (t : A ⊗[ℝ] A) ∉ m := t.2
  have hs' : μ (s : A ⊗[ℝ] A) ∉ m := s.2
  have hts : μ (t : A ⊗[ℝ] A) * μ (s : A ⊗[ℝ] A) ∉ m := fun h =>
    ((Ideal.IsMaximal.isPrime ‹_›).mem_or_mem h).elim ht' hs'
  rw [smul_smul, Algebra.smul_def] at h3
  rcases mul_eq_zero.mp h3.symm with h4 | h4
  · exact hφ _ hts h4
  · exact hDf h4

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- In characteristic zero, each element of an algebraically independent set has a derivation
that is `1` on it and `0` on the other elements. -/
theorem exists_derivation {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]
    {s : Set K} (hs : AlgebraicIndepOn k id s) {a : K} (ha : a ∈ s) :
    ∃ D : Derivation k K K, D a = 1 ∧ ∀ b ∈ s, b ≠ a → D b = 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  have hv : AlgebraicIndependent k ((↑) : t → K) := ht.1
  let S := Algebra.adjoin k (Set.range ((↑) : t → K))
  let F := IntermediateField.adjoin k (Set.range ((↑) : t → K))
  have : Algebra.IsAlgebraic F K := ht.isAlgebraic_field
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale S F := .of_isLocalization (nonZeroDivisors S)
  have : Algebra.FormallyEtale S K := .comp S F K
  let e : MvPolynomial t k ≃ₐ[k] S := hv.aevalEquiv
  let i₀ : t := ⟨a, hst ha⟩
  let lin : S →ₗ[k] K := (Algebra.linearMap S K).restrictScalars k ∘ₗ e.toLinearMap ∘ₗ
    (MvPolynomial.pderiv i₀).toLinearMap ∘ₗ e.symm.toLinearMap
  have hlin : ∀ x : S, lin x = algebraMap S K (e (MvPolynomial.pderiv i₀ (e.symm x))) := fun x => rfl
  let DS : Derivation k S K := Derivation.mk' lin (by
    intro x y
    rw [hlin, hlin, hlin, map_mul, Derivation.leibniz]
    simp [Algebra.smul_def])
  let ℓ : Ω[K⁄k] →ₗ[K] K := (LinearMap.liftBaseChange K DS.liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k S K).symm.toLinearMap
  let DK : Derivation k K K := ℓ.compDer (KaehlerDifferential.D k K)
  have hDK : ∀ x : S, DK (algebraMap S K x) = DS x := by
    intro x
    change LinearMap.liftBaseChange K DS.liftKaehlerDifferential
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k S K).symm
        (KaehlerDifferential.D k K (algebraMap S K x))) = DS x
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    simp
  have hX : ∀ j : t, DK (j : K) = if i₀ = j then 1 else 0 := by
    intro j
    have h1 : (j : K) = algebraMap S K (e (MvPolynomial.X j)) := by
      rw [hv.algebraMap_aevalEquiv]; simp
    rw [h1, hDK]
    change lin _ = _
    rw [hlin, AlgEquiv.symm_apply_apply, MvPolynomial.pderiv_X]
    by_cases h : i₀ = j
    · simp [h]
    · simp [h]
  refine ⟨DK, ?_, ?_⟩
  · simpa using hX i₀
  · intro b hb hba
    have := hX ⟨b, hst hb⟩
    simpa [i₀, Subtype.ext_iff, Ne.symm hba] using this

/-- Expansion of the bivariate evaluation as a finite sum. -/
theorem evalEval_eq_sum (P : ℝ[X][X]) (x y : ℝ) :
    P.evalEval x y = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval x * y ^ j := by
  have h1 : Polynomial.eval (Polynomial.C y) P =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (Polynomial.C y) ^ j :=
    Polynomial.eval_eq_sum_range (Polynomial.C y)
  rw [Polynomial.evalEval, h1, Polynomial.eval_finsetSum]
  simp

/-- `exp` is transcendental over polynomials: no nonzero `P(y, exp y)` vanishes identically. -/
theorem exp_transc (P : ℝ[X][X]) (h : ∀ y : ℝ, P.evalEval y (Real.exp y) = 0) : P = 0 := by
  by_contra hP
  set d := P.natDegree with hd
  have hlc : P.coeff d ≠ 0 := by
    rw [hd, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have key : ∀ y : ℝ, (P.coeff d).eval y =
      -∑ j ∈ Finset.range d, ((P.coeff j).eval y / Real.exp y) * (Real.exp (-y)) ^ (d - 1 - j) := by
    intro y
    have h1 := h y
    rw [evalEval_eq_sum, Finset.sum_range_succ] at h1
    have hE : Real.exp y ≠ 0 := Real.exp_ne_zero y
    have h2 : ∑ j ∈ Finset.range d, (P.coeff j).eval y * Real.exp y ^ j =
        (∑ j ∈ Finset.range d, ((P.coeff j).eval y / Real.exp y) * (Real.exp (-y)) ^ (d - 1 - j)) *
          Real.exp y ^ d := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < d := Finset.mem_range.mp hj
      obtain ⟨k, hk⟩ : ∃ k, d = j + 1 + k := ⟨d - 1 - j, by omega⟩
      have hk' : d - 1 - j = k := by omega
      have hF : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have hFk : Real.exp (-y) ^ k * Real.exp y ^ k = 1 := by rw [← mul_pow, hF, one_pow]
      rw [hk', hk, pow_add, pow_add, pow_one]
      calc (P.coeff j).eval y * Real.exp y ^ j
          = (P.coeff j).eval y / Real.exp y * Real.exp y * Real.exp y ^ j *
              (Real.exp (-y) ^ k * Real.exp y ^ k) := by rw [hFk]; field_simp
        _ = _ := by ring
    rw [h2] at h1
    have h3 : (∑ j ∈ Finset.range d, ((P.coeff j).eval y / Real.exp y) *
        (Real.exp (-y)) ^ (d - 1 - j) + (P.coeff d).eval y) * Real.exp y ^ d = 0 := by
      rw [add_mul]; exact h1
    have h4 := (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ hE)
    linarith
  have hlim : Tendsto (fun y : ℝ => (P.coeff d).eval y) atTop (𝓝 0) := by
    have : Tendsto (fun y : ℝ => -∑ j ∈ Finset.range d,
        ((P.coeff j).eval y / Real.exp y) * (Real.exp (-y)) ^ (d - 1 - j)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ => ∑ j ∈ Finset.range d,
          ((P.coeff j).eval y / Real.exp y) * (Real.exp (-y)) ^ (d - 1 - j)) atTop
          (𝓝 (∑ j ∈ Finset.range d, (0 : ℝ) * 0 ^ (d - 1 - j))) := by
        refine tendsto_finsetSum _ fun j _ => ?_
        exact (Polynomial.tendsto_div_exp_atTop (P.coeff j)).mul
          (Real.tendsto_exp_neg_atTop_nhds_zero.pow _)
      simpa using h0.neg
    exact this.congr fun y => (key y).symm
  have h5 := ((P.coeff d).tendsto_nhds_iff).mp hlim
  have h6 : (P.coeff d).leadingCoeff = 0 := h5.1
  exact hlc (Polynomial.leadingCoeff_eq_zero.mp h6)

/-- A nonzero `P(y, exp y)` cannot vanish along a sequence of nonzero points tending to `0`. -/
theorem exp_transc_seq (P : ℝ[X][X]) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (ha0 : ∀ n, a n ≠ 0)
    (h : ∃ᶠ n in atTop, P.evalEval (a n) (Real.exp (a n)) = 0) : P = 0 := by
  apply exp_transc
  have han : AnalyticOnNhd ℝ (fun y : ℝ => P.evalEval y (Real.exp y)) Set.univ := by
    have : (fun y : ℝ => P.evalEval y (Real.exp y)) =
        fun y => ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval y * Real.exp y ^ j := by
      funext y; exact evalEval_eq_sum P y _
    rw [this]
    intro z _
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    have h1 : AnalyticAt ℝ (fun y : ℝ => (P.coeff j).eval y) z := by
      simpa using (analyticAt_id (𝕜 := ℝ) (z := z)).aeval_polynomial (P.coeff j)
    exact h1.mul ((analyticOnNhd_rexp z (Set.mem_univ z)).pow j)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), (fun y : ℝ => P.evalEval y (Real.exp y)) z = 0 := by
    have ht : Tendsto a atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun n => ha0 n⟩
    exact ht.frequently h
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq
  intro y
  exact this (Set.mem_univ y)

/-- Bivariate evaluation through a ring map, written with `eval₂`. -/
theorem evalEval_map_eq {K : Type*} [CommRing K] (ρ : ℝ →+* K) (ε τ : K) (P : ℝ[X][X]) :
    (P.map (Polynomial.mapRingHom ρ)).evalEval ε τ =
      Polynomial.eval₂ (Polynomial.eval₂RingHom ρ ε) τ P := by
  rw [← Polynomial.eval₂_evalRingHom, Polynomial.eval₂_map]
  congr 1
  ext p <;> simp

/-- The pair `(a, exp a)` satisfies no polynomial relation in the germ field. -/
theorem germ_hT (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (ha0 : ∀ n, a n ≠ 0)
    (ρ : ℝ →+* (hyperfilter ℕ : Filter ℕ).Germ ℝ)
    (hρ : ρ = (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (algebraMap ℝ (ℕ → ℝ)))
    (P : ℝ[X][X])
    (hP : Polynomial.eval₂ (Polynomial.eval₂RingHom ρ (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) a))
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) (fun n => Real.exp (a n))) P = 0) : P = 0 := by
  set Φ := Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ) with hΦ
  set b : ℕ → ℝ := fun n => Real.exp (a n) with hb
  set c : ℝ →+* (ℕ → ℝ) := algebraMap ℝ (ℕ → ℝ) with hc
  set Q : (ℕ → ℝ)[X][X] := P.map (Polynomial.mapRingHom c) with hQ
  have h4 : Q.evalEval a b = fun n => P.evalEval (a n) (b n) := by
    funext n
    have := Polynomial.map_mapRingHom_evalEval (Pi.evalRingHom (fun _ : ℕ => ℝ) n) Q a b
    rw [hQ, Polynomial.map_map, Polynomial.mapRingHom_comp] at this
    have hid : (Pi.evalRingHom (fun _ : ℕ => ℝ) n).comp c = RingHom.id ℝ := by ext r; rfl
    rw [hid] at this
    simpa using this.symm
  have h1 : Φ (Q.evalEval a b) = (P.map (Polynomial.mapRingHom ρ)).evalEval (Φ a) (Φ b) := by
    rw [← Polynomial.map_mapRingHom_evalEval Φ Q a b, hQ, Polynomial.map_map,
      Polynomial.mapRingHom_comp, hρ]
  rw [← evalEval_map_eq, ← h1, h4] at hP
  have h5 : (fun n => P.evalEval (a n) (b n)) =ᶠ[(hyperfilter ℕ : Filter ℕ)] (0 : ℕ → ℝ) :=
    Germ.coe_eq.mp hP
  have h6 : ∃ᶠ n in atTop, P.evalEval (a n) (Real.exp (a n)) = 0 :=
    (h5.frequently).filter_mono Nat.hyperfilter_le_atTop
  exact exp_transc_seq P a ha ha0 h6

/-- A pair with no polynomial relation is algebraically independent. -/
theorem indep_pair {K : Type*} [Field K] [Algebra ℝ K] (ε τ : K)
    (hT : ∀ P : ℝ[X][X],
      Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℝ K) ε) τ P = 0 → P = 0) :
    ε ≠ τ ∧ AlgebraicIndepOn ℝ id ({τ, ε} : Set K) := by
  have hne : ε ≠ τ := by
    intro h
    have := hT (Polynomial.X - Polynomial.C Polynomial.X) (by simp [h])
    exact Polynomial.X_sub_C_ne_zero _ this
  refine ⟨hne, ?_⟩
  have htr : Transcendental ℝ ε := by
    rw [transcendental_iff]
    intro p hp
    have := hT (Polynomial.C p) (by simpa [Polynomial.aeval_def] using hp)
    exact Polynomial.C_eq_zero.mp this
  have hs : AlgebraicIndepOn ℝ id ({ε} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨ε, rfl⟩ : ({ε} : Set K))).mpr htr
  refine hs.insert ?_
  rw [Set.image_id, id, transcendental_iff]
  intro Q hQ
  let π : ℝ[X] →ₐ[ℝ] Algebra.adjoin ℝ ({ε} : Set K) :=
    (Polynomial.aeval ε).codRestrict _ (fun p => by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, rfl⟩
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective π.toRingHom hπ Q
  have h0 : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℝ K) ε) τ P = 0 := by
    have hcomp : (algebraMap (Algebra.adjoin ℝ ({ε} : Set K)) K).comp π.toRingHom =
        Polynomial.eval₂RingHom (algebraMap ℝ K) ε := by
      apply Polynomial.ringHom_ext
      · intro r
        simp [π]
      · simp [π]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hQ
    exact hQ
  rw [hT P h0, Polynomial.map_zero]

/-- Smoothness of a weighted parametric integral, by differentiation under the integral sign. -/
theorem param_int_contDiff (p : ℝ) : ∀ (n : ℕ) (k : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
    ContDiff ℝ n (fun y : ℝ => ∫ t in (0 : ℝ)..1, t ^ k * φ (p + t * (y - p))) := by
  intro n
  induction n with
  | zero =>
    intro k φ hφ
    rw [Nat.cast_zero, contDiff_zero]
    have hc : Continuous (Function.uncurry fun (y : ℝ) (t : ℝ) => t ^ k * φ (p + t * (y - p))) := by
      have := hφ.continuous
      unfold Function.uncurry
      fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  | succ n ih =>
    intro k φ hφ
    have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hφc : Continuous φ := hφ.continuous
    have hφ'c : Continuous (deriv φ) := hφ'.continuous
    have hder : ∀ y₀ : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..1, t ^ k * φ (p + t * (y - p)))
        (∫ t in (0 : ℝ)..1, t ^ (k + 1) * deriv φ (p + t * (y₀ - p))) y₀ := by
      intro y₀
      have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ (k + 1) * deriv φ (p + q.1 * (q.2 - p)) := by
        fun_prop
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall y₀ 1)).exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ 1) hcont.continuousOn
      have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (a := 0) (b := 1) (x₀ := y₀)
        (F := fun (y : ℝ) (t : ℝ) => t ^ k * φ (p + t * (y - p)))
        (F' := fun (y : ℝ) (t : ℝ) => t ^ (k + 1) * deriv φ (p + t * (y - p)))
        (bound := fun _ => C) (s := Metric.ball y₀ 1) (Metric.ball_mem_nhds y₀ one_pos)
        (Eventually.of_forall fun x => by
          have : Continuous fun t : ℝ => t ^ k * φ (p + t * (x - p)) := by fun_prop
          exact this.aestronglyMeasurable)
        (by
          have : Continuous fun t : ℝ => t ^ k * φ (p + t * (y₀ - p)) := by fun_prop
          exact this.intervalIntegrable _ _)
        (by
          have : Continuous fun t : ℝ => t ^ (k + 1) * deriv φ (p + t * (y₀ - p)) := by fun_prop
          exact this.aestronglyMeasurable)
        (Eventually.of_forall fun t ht x hx => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hC (t, x) ⟨Set.Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hx⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun t _ x _ => by
          have h1 : HasDerivAt (fun x : ℝ => p + t * (x - p)) t x := by
            simpa using (((hasDerivAt_id x).sub_const p).const_mul t).const_add p
          have h2 : HasDerivAt φ (deriv φ (p + t * (x - p))) (p + t * (x - p)) :=
            ((hφ.differentiable (by simp)) _).hasDerivAt
          have h3 := (h2.comp x h1).const_mul (t ^ k)
          exact h3.congr_deriv (by ring))
      exact key.2
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hder y).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hd : deriv (fun y : ℝ => ∫ t in (0 : ℝ)..1, t ^ k * φ (p + t * (y - p))) =
        fun y => ∫ t in (0 : ℝ)..1, t ^ (k + 1) * deriv φ (p + t * (y - p)) :=
      funext fun y => (hder y).deriv
    rw [hd]
    exact ih (k + 1) (deriv φ) hφ'

/-- Hadamard's lemma on the real line. -/
theorem hadamard (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (p : ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ y, F y - F p = (y - p) * h y := by
  have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, deriv F (p + t * (y - p)), ?_, ?_⟩
  · rw [contDiff_infty]
    intro n
    simpa using param_int_contDiff p n 0 (deriv F) hF'
  · intro y
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (p + t * (y - p)))
        ((y - p) * deriv F (p + t * (y - p))) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => p + t * (y - p)) (y - p) t := by
        simpa using ((hasDerivAt_id t).mul_const (y - p)).const_add p
      have h2 : HasDerivAt F (deriv F (p + t * (y - p))) (p + t * (y - p)) :=
        ((hF.differentiable (by simp)) _).hasDerivAt
      have h3 := h2.comp t h1
      exact h3.congr_deriv (by ring)
    have hc : Continuous fun t : ℝ => (y - p) * deriv F (p + t * (y - p)) := by
      have := hF'.continuous
      fun_prop
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h4
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h4
    linarith

theorem exists_model : ∃ I : ModelWithCorners ℝ ℝ (Set.Icc (0 : ℝ) 1),
    ∀ z : Set.Icc (0 : ℝ) 1, I z = (z : ℝ) := by
  let φ : PartialEquiv (Set.Icc (0 : ℝ) 1) ℝ :=
    { toFun := Subtype.val
      invFun := Set.projIcc 0 1 zero_le_one
      source := Set.univ
      target := Set.Icc 0 1
      map_source' := fun x _ => x.2
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun x _ => Set.projIcc_val zero_le_one x
      right_inv' := fun x hx => by simp [Set.projIcc_of_mem zero_le_one hx] }
  have hint : (interior φ.target).Nonempty := by
    change (interior (Set.Icc (0 : ℝ) 1)).Nonempty
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨ModelWithCorners.ofConvexRange φ rfl (convex_Icc 0 1) continuous_subtype_val
    (continuous_projIcc (h := zero_le_one)) hint, ?_⟩
  intro z
  rfl

section
variable (I : ModelWithCorners ℝ ℝ (Set.Icc (0 : ℝ) 1)) (hI : ∀ z : Set.Icc (0 : ℝ) 1, I z = (z : ℝ))
include hI

theorem range_I : Set.range I = Set.Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    rw [hI]; exact z.2
  · intro hy
    exact ⟨⟨y, hy⟩, hI _⟩

theorem lift (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ∃ g : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯, ∀ z, g z = F z := by
  have h : (fun z : Set.Icc (0 : ℝ) 1 => F z) = F ∘ I := by funext z; simp [hI]
  refine ⟨⟨fun z => F z, ?_⟩, fun z => rfl⟩
  rw [h]
  exact hF.contMDiff.comp I.contMDiff

theorem smooth_at (g : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => g (I.symm y)) y := by
  have hyr : y ∈ Set.range I := by rw [range_I I hI]; exact Set.Ioo_subset_Icc_self hy
  have hz : I (I.symm y) = y := I.right_inv hyr
  have h := (contMDiffAt_iff.mp (g.contMDiff (I.symm y))).2
  simp only [mfld_simps, chartAt_self_eq] at h
  rw [hz] at h
  exact h.contDiffAt (by rw [range_I I hI]; exact Icc_mem_nhds hy.1 hy.2)

/-- Local Hadamard lemma in the algebra of smooth functions on `[0,1]`, at the point `1/2`. -/
theorem had_mfd (p : Set.Icc (0 : ℝ) 1) (hp : (p : ℝ) = 1 / 2)
    (x : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) (hx : ∀ z, x z = (z : ℝ) - 1 / 2)
    (g : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) :
    ∃ u h : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯, ∃ c : ℝ, u p ≠ 0 ∧
      u * (g - algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) c) = x * h := by
  let ψ₁ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ψ₂ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hsymm : ∀ z : Set.Icc (0 : ℝ) 1, I.symm (z : ℝ) = z := fun z => by
    rw [← hI z]; exact I.left_inv z
  have hF : ContDiff ℝ ∞ (fun y : ℝ => ψ₁ y * g (I.symm y)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · exact ψ₁.contDiffAt.mul (smooth_at I hI g y hy)
    · have hmem : y ∈ {y' : ℝ | (1 / 4 : ℝ) < dist y' (1 / 2)} := by
        simp only [Set.mem_ofPred_eq, Real.dist_eq]
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hy
        rcases hy with hy | hy
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hopen : IsOpen {y' : ℝ | (1 / 4 : ℝ) < dist y' (1 / 2)} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have heq : (fun y : ℝ => ψ₁ y * g (I.symm y)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with y' hy'
        have : ψ₁ y' = 0 := ψ₁.zero_of_le_dist (le_of_lt hy')
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  obtain ⟨h₀, hh₀, hid⟩ := hadamard _ hF (1 / 2)
  obtain ⟨u, hu⟩ := lift I hI (fun y => ψ₂ y) ψ₂.contDiff
  obtain ⟨h, hh⟩ := lift I hI (fun y => ψ₂ y * h₀ y) (ψ₂.contDiff.mul hh₀)
  have hψ₁ : ψ₁ (1 / 2) = 1 := ψ₁.one_of_mem_closedBall (Metric.mem_closedBall_self ψ₁.rIn_pos.le)
  have hψ₂ : ψ₂ (1 / 2) = 1 := ψ₂.one_of_mem_closedBall (Metric.mem_closedBall_self ψ₂.rIn_pos.le)
  refine ⟨u, h, g p, ?_, ?_⟩
  · rw [hu, hp, hψ₂]; exact one_ne_zero
  · ext z
    have e1 : (u * (g - algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) (g p))) z =
        ψ₂ z * (g z - g p) := by
      have ec : (algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) (g p)) z = g p := rfl
      simp [hu, ec]
    have e2 : (x * h) z = ((z : ℝ) - 1 / 2) * (ψ₂ z * h₀ z) := by
      simp [hx, hh]
    rw [e1, e2]
    by_cases hz0 : ψ₂ (z : ℝ) = 0
    · rw [hz0]; ring
    · have hzs : (z : ℝ) ∈ Function.support ψ₂ := hz0
      rw [ψ₂.support_eq, Metric.mem_ball] at hzs
      have h1 : ψ₁ (z : ℝ) = 1 := ψ₁.one_of_mem_closedBall (Metric.mem_closedBall.mpr hzs.le)
      have h2 := hid (z : ℝ)
      simp only [h1, hψ₁, one_mul, hsymm z] at h2
      have h3 : I.symm (1 / 2 : ℝ) = p := by rw [← hp]; exact hsymm p
      rw [h3] at h2
      rw [h2]; ring

end

/-- Abstract assembly: a ring map to a field along which `x` and `f` are algebraically
independent, plus the local Hadamard property, prevents finite generation. -/
theorem main_abstract {A : Type*} [CommRing A] [Algebra ℝ A] {K : Type*} [Field K]
    (φ : A →+* K) (m : Ideal A) [m.IsMaximal] (hφ : ∀ u : A, u ∉ m → φ u ≠ 0)
    (x f : A) (hxm : x ∈ m)
    (hT : ∀ P : ℝ[X][X], Polynomial.eval₂
      (Polynomial.eval₂RingHom (φ.comp (algebraMap ℝ A)) (φ x)) (φ f) P = 0 → P = 0)
    (had : ∀ g : A, ∃ u h : A, ∃ c : ℝ, u ∉ m ∧ u * (g - algebraMap ℝ A c) = x * h)
    (hP : (Ideal.comap (lmul' ℝ (S := A)).toRingHom m).primeCompl ≤
      Submonoid.comap (lmul' ℝ (S := A)).toRingHom m.primeCompl) :
    ¬ (RingHom.ker (IsLocalization.map (Localization m.primeCompl)
        (lmul' ℝ (S := A)).toRingHom hP :
        Localization (Ideal.comap (lmul' ℝ (S := A)).toRingHom m).primeCompl →+*
          Localization m.primeCompl)).FG := by
  let _ : Algebra A K := φ.toAlgebra
  let _ : Algebra ℝ K := (φ.comp (algebraMap ℝ A)).toAlgebra
  have : IsScalarTower ℝ A K := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  obtain ⟨hne, hind⟩ := indep_pair (φ x) (φ f) hT
  obtain ⟨DK, hD1, hD0⟩ := exists_derivation hind (a := φ f) (by simp)
  have hDx : DK (φ x) = 0 := hD0 (φ x) (by simp) hne
  refine ker_not_fg m (K := K) hφ x f hxm (DK.compAlgebraMap A) ?_ ?_ had hP
  · exact hDx
  · change DK (φ f) ≠ 0
    rw [hD1]; exact one_ne_zero

theorem final (I : ModelWithCorners ℝ ℝ (Set.Icc (0 : ℝ) 1))
    (hI : ∀ z : Set.Icc (0 : ℝ) 1, I z = (z : ℝ)) :
    ¬ OMA.S_mo_294146.IsLodaySmooth ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) := by
  intro hL
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let ev : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯ →+* ℝ :=
    (Pi.evalRingHom (fun _ : Set.Icc (0 : ℝ) 1 => ℝ) p).comp ContMDiffMap.coeFnRingHom
  have hev : ∀ u, ev u = u p := fun u => rfl
  let m : Ideal (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) := RingHom.ker ev
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev (fun r =>
    ⟨algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) r, by rw [hev]; rfl⟩)
  have hm : ∀ u, u ∈ m ↔ u p = 0 := fun u => by rw [RingHom.mem_ker, hev]
  let xs : ℕ → Set.Icc (0 : ℝ) 1 := fun n => ⟨1 / 2 + 1 / ((n : ℝ) + 3), by
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have h4 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h5 : 0 < 1 / ((n : ℝ) + 3) := by positivity
    constructor <;> linarith⟩
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := h1.comp (tendsto_add_atTop_nat 2)
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, a]
    push_cast
    ring
  have ha0 : ∀ n, a n ≠ 0 := fun n => by
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    exact (one_div_pos.mpr h3).ne'
  let seq : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯ →+* (ℕ → ℝ) := RingHom.pi (fun n =>
    (Pi.evalRingHom (fun _ : Set.Icc (0 : ℝ) 1 => ℝ) (xs n)).comp ContMDiffMap.coeFnRingHom)
  have hseq : ∀ u n, seq u n = u (xs n) := fun u n => rfl
  let Φ : (ℕ → ℝ) →+* (hyperfilter ℕ : Filter ℕ).Germ ℝ :=
    Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ)
  let φ : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯ →+* (hyperfilter ℕ : Filter ℕ).Germ ℝ := Φ.comp seq
  obtain ⟨x, hx⟩ := lift I hI (fun y => y - 1 / 2) (contDiff_id.sub contDiff_const)
  obtain ⟨f, hf⟩ := lift I hI (fun y => Real.exp (y - 1 / 2))
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))
  have hxm : x ∈ m := by
    rw [hm, hx]
    change (1 / 2 : ℝ) - 1 / 2 = 0
    ring
  have hφ : ∀ u, u ∉ m → φ u ≠ 0 := by
    intro u hu h0
    rw [hm] at hu
    have h1 : (fun n => u (xs n)) =ᶠ[(hyperfilter ℕ : Filter ℕ)] (0 : ℕ → ℝ) := Germ.coe_eq.mp h0
    have h2 : ∃ᶠ n in atTop, u (xs n) = 0 := h1.frequently.filter_mono Nat.hyperfilter_le_atTop
    have hxs : Tendsto xs atTop (𝓝 p) := by
      rw [tendsto_subtype_rng]
      have := ha.const_add (1 / 2 : ℝ)
      simpa [a, xs, p] using this
    have h3 : Tendsto (fun n => u (xs n)) atTop (𝓝 (u p)) :=
      (u.contMDiff.continuous.tendsto p).comp hxs
    have h4 : ∀ᶠ n in atTop, u (xs n) ≠ 0 := h3.eventually_ne hu
    obtain ⟨n, hn1, hn2⟩ := (h2.and_eventually h4).exists
    exact hn2 hn1
  have hφx : φ x = Φ a := by
    change Φ (seq x) = Φ a
    congr 1
    funext n
    rw [hseq, hx]
    simp [xs, a]
  have hφf : φ f = Φ (fun n => Real.exp (a n)) := by
    change Φ (seq f) = Φ (fun n => Real.exp (a n))
    congr 1
    funext n
    rw [hseq, hf]
    simp [xs, a]
  have hρ : φ.comp (algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯)) =
      Φ.comp (algebraMap ℝ (ℕ → ℝ)) := by
    ext r
    rfl
  have hT : ∀ P : ℝ[X][X], Polynomial.eval₂ (Polynomial.eval₂RingHom
      (φ.comp (algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯))) (φ x)) (φ f) P = 0 → P = 0 := by
    intro P hP
    rw [hφx, hφf] at hP
    exact germ_hT a ha ha0 _ hρ P hP
  have had : ∀ g : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯, ∃ u h : C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯,
      ∃ c : ℝ, u ∉ m ∧ u * (g - algebraMap ℝ (C^∞⟮I, Set.Icc (0 : ℝ) 1; ℝ⟯) c) = x * h := by
    intro g
    obtain ⟨u, h, c, hu, e⟩ := had_mfd I hI p rfl x hx g
    exact ⟨u, h, c, fun hmem => hu ((hm u).mp hmem), e⟩
  obtain ⟨rs, -, hrs⟩ := hL m
  have hfg : (Ideal.ofList rs).FG := Submodule.fg_span (List.finite_toSet rs)
  rw [hrs] at hfg
  exact main_abstract φ m hφ x f hxm hT had _ hfg

end OMA.P_mo_294146

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294146.main) := by
  intro h
  obtain ⟨I, hI⟩ := OMA.P_mo_294146.exists_model
  exact OMA.P_mo_294146.final I hI (h I)

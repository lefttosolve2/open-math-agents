import Mathlib

/-!
# Grossencharacters of order 2 on cubic extensions of number fields

Source: https://mathoverflow.net/questions/185994
Asked by user on MathOverflow (2014), no answers.

Let `E / K` be a cubic extension of number fields, and let `ν` be a Grossencharacter of the
idele class group `I_E / E^×` (a continuous homomorphism `(AdeleRing (𝓞 E) E)ˣ →* ℂˣ`
trivial on the diagonal image of `Eˣ`) such that `ν ^ 2 = 1` and `ν` restricted to `I_K / K^×`
is trivial. Does this imply `ν` is necessarily trivial?
-/

namespace OMA.S_mo_185994

open NumberField IsDedekindDomain

noncomputable def infinitePlaceMap {K E : Type} [Field K] [Field E] [Algebra K E]
    (w : InfinitePlace E) : (w.comap (algebraMap K E)).Completion →+* w.Completion :=
  let v := w.comap (algebraMap K E)
  let baseHom : WithAbs v.1 →+* w.Completion :=
    (algebraMap E w.Completion).comp ((algebraMap K E).comp (WithAbs.equiv v.1).toRingHom)
  have hiso : Isometry baseHom := by
    refine AddMonoidHomClass.isometry_of_norm baseHom fun x => ?_
    change ‖algebraMap E w.Completion (algebraMap K E ((WithAbs.equiv v.1) x))‖ = ‖x‖
    have h1 : algebraMap E w.Completion (algebraMap K E ((WithAbs.equiv v.1) x)) =
        ⟨(WithAbs.equiv w.1).symm (algebraMap K E ((WithAbs.equiv v.1) x))⟩ := rfl
    rw [h1, InfinitePlace.Completion.norm_coe]
    rfl
  let ext := UniformSpace.Completion.extensionHom baseHom hiso.continuous
  { toFun := fun z => ext z.toCompletion
    map_one' := by
      have : (1 : v.Completion).toCompletion = 1 := rfl
      rw [this, map_one]
    map_mul' := fun a b => by
      have : (a * b).toCompletion = a.toCompletion * b.toCompletion := rfl
      rw [this, map_mul]
    map_zero' := by
      have : (0 : v.Completion).toCompletion = 0 := rfl
      rw [this, map_zero]
    map_add' := fun a b => by
      have : (a + b).toCompletion = a.toCompletion + b.toCompletion := rfl
      rw [this, map_add] }

noncomputable def infiniteAdeleMap (K E : Type) [Field K] [Field E] [Algebra K E] :
    InfiniteAdeleRing K →+* InfiniteAdeleRing E :=
  RingHom.pi fun w => (infinitePlaceMap w).comp (Pi.evalRingHom _ (w.comap (algebraMap K E)))

noncomputable def adicCompletionMapWithBound {K E : Type} [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] (w : HeightOneSpectrum (𝓞 E)) :
    { g : HeightOneSpectrum.adicCompletion K (w.under (𝓞 K)) →+*
        HeightOneSpectrum.adicCompletion E w //
      Set.MapsTo g (HeightOneSpectrum.adicCompletionIntegers K (w.under (𝓞 K)))
        (HeightOneSpectrum.adicCompletionIntegers E w) } :=
  let v := w.under (𝓞 K)
  let f : 𝓞 K →+* 𝓞 E := algebraMap (𝓞 K) (𝓞 E)
  let e : ℕ :=
    (Associates.mk w.asIdeal).count (Associates.mk (Ideal.map f v.asIdeal)).factors
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply FaithfulSMul.algebraMap_injective K E
    have h1 : algebraMap (𝓞 K) E a = algebraMap (𝓞 E) E (f a) :=
      (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E a).symm
    have h2 : algebraMap (𝓞 K) E b = algebraMap (𝓞 E) E (f b) :=
      (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E b).symm
    have h3 : algebraMap (𝓞 E) E (f a) = algebraMap (𝓞 E) E (f b) := by rw [hab]
    have h4 : algebraMap (𝓞 K) E a = algebraMap (𝓞 K) E b := by rw [h1, h2, h3]
    simpa [IsScalarTower.algebraMap_apply (𝓞 K) K E] using h4
  have hfaithful : FaithfulSMul (𝓞 K) (𝓞 E) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 E)).mpr hf_inj
  have hmap_ne : ∀ {I : Ideal (𝓞 K)}, I ≠ ⊥ → Ideal.map f I ≠ ⊥ := fun hI =>
    @Ideal.map_ne_bot_of_ne_bot _ _ _ _ _ hfaithful _ hI
  have hw_irred : Irreducible w.asIdeal :=
    (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible
  have he_pos : 1 ≤ e := by
    have hne : Ideal.map f v.asIdeal ≠ ⊥ := hmap_ne v.ne_bot
    have hle : Ideal.map f v.asIdeal ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (HeightOneSpectrum.under_asIdeal (𝓞 K) w)
    have hdvd : w.asIdeal ∣ Ideal.map f v.asIdeal := Ideal.dvd_iff_le.mpr hle
    have hne0 : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.map f v.asIdeal)).factors ≠ 0 :=
      (Associates.count_ne_zero_iff_dvd hne hw_irred).mpr hdvd
    exact Nat.pos_of_ne_zero hne0
  have hcount : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
      (Associates.mk w.asIdeal).count (Associates.mk (Ideal.map f I)).factors =
        e * (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
    intro I hI
    have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
      Ideal.prod_normalizedFactors_eq_self hI
    rw [← hprod]
    generalize hs : UniqueFactorizationMonoid.normalizedFactors I = s
    have hs_prime : ∀ p ∈ s, p.IsPrime ∧ p ≠ ⊥ := by
      intro p hp
      rw [← hs] at hp
      have hp' := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
      exact ⟨Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
    clear hs hprod hI I
    induction s using Multiset.induction with
    | empty =>
      rw [Multiset.prod_zero, Ideal.one_eq_top, Ideal.map_top]
      have h1 : (⊤ : Ideal (𝓞 E)) = 1 := Ideal.one_eq_top.symm
      have h2 : (⊤ : Ideal (𝓞 K)) = 1 := Ideal.one_eq_top.symm
      rw [h1, h2]
      have hzE : (Associates.mk w.asIdeal).count (Associates.mk (1 : Ideal (𝓞 E))).factors = 0 := by
        by_contra hc
        exact hw_irred.not_isUnit
          (isUnit_of_dvd_one ((Associates.count_ne_zero_iff_dvd one_ne_zero hw_irred).mp hc))
      have hzK : (Associates.mk v.asIdeal).count (Associates.mk (1 : Ideal (𝓞 K))).factors = 0 := by
        by_contra hc
        have hv_irred0 := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
        exact hv_irred0.not_isUnit
          (isUnit_of_dvd_one ((Associates.count_ne_zero_iff_dvd one_ne_zero hv_irred0).mp hc))
      rw [hzE, hzK, mul_zero]
    | @cons p s ih =>
      have hp_pr := (hs_prime p (Multiset.mem_cons_self p s)).1
      have hp_ne := (hs_prime p (Multiset.mem_cons_self p s)).2
      have ih' := ih (fun q hq => hs_prime q (Multiset.mem_cons_of_mem hq))
      have hs_ne : s.prod ≠ ⊥ := by
        have hmem : ∀ q ∈ s, q ≠ ⊥ := fun q hq => (hs_prime q (Multiset.mem_cons_of_mem hq)).2
        clear ih ih' hs_prime hp_pr hp_ne
        induction s using Multiset.induction with
        | empty => simp
        | @cons q t iht =>
          rw [Multiset.prod_cons]
          exact mul_ne_zero (hmem q (Multiset.mem_cons_self q t))
            (iht fun r hr => hmem r (Multiset.mem_cons_of_mem hr))
      have hmap_p_ne : Ideal.map f p ≠ ⊥ := hmap_ne hp_ne
      have hmap_s_ne : Ideal.map f s.prod ≠ ⊥ := hmap_ne hs_ne
      have hv_irred : Irreducible (Associates.mk v.asIdeal) :=
        Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
      have hw_mk_irred : Irreducible (Associates.mk w.asIdeal) :=
        Associates.irreducible_mk.mpr hw_irred
      rw [Multiset.prod_cons, Ideal.map_mul, ← Associates.mk_mul_mk, ← Associates.mk_mul_mk]
      rw [Associates.count_mul (Associates.mk_ne_zero.mpr hmap_p_ne)
        (Associates.mk_ne_zero.mpr hmap_s_ne) hw_mk_irred]
      rw [Associates.count_mul (Associates.mk_ne_zero.mpr hp_ne)
        (Associates.mk_ne_zero.mpr hs_ne) hv_irred]
      rw [ih', mul_add]
      congr 1
      by_cases hpv : p = v.asIdeal
      · subst hpv
        have h1 : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.map f v.asIdeal)).factors = e := rfl
        have h2 : (Associates.mk v.asIdeal).count (Associates.mk v.asIdeal).factors = 1 :=
          Associates.count_self hv_irred
        rw [h1, h2, mul_one]
      · have hnotdvd : ¬ w.asIdeal ∣ Ideal.map f p := by
          rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
          intro hle
          have hcom : Ideal.comap f w.asIdeal = v.asIdeal :=
            (HeightOneSpectrum.under_asIdeal (𝓞 K) w).symm
          rw [hcom] at hle
          exact hpv ((hp_pr.isMaximal hp_ne).eq_of_le v.isPrime.ne_top hle)
        have hc1 : (Associates.mk w.asIdeal).count
            (Associates.mk (Ideal.map f p)).factors = 0 := by
          by_contra hc
          exact hnotdvd ((Associates.count_ne_zero_iff_dvd hmap_p_ne hw_irred).mp hc)
        have hc2 : (Associates.mk v.asIdeal).count (Associates.mk p).factors = 0 := by
          by_contra hc
          have hv_irred0 : Irreducible v.asIdeal :=
            (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
          have hdvd : v.asIdeal ∣ p :=
            (Associates.count_ne_zero_iff_dvd hp_ne hv_irred0).mp hc
          exact hpv ((hp_pr.isMaximal hp_ne).eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd))
        rw [hc1, hc2, mul_zero]
  have hval_int : ∀ (r : 𝓞 K), w.intValuation (f r) = (v.intValuation r) ^ e := by
    intro r
    by_cases hr : r = 0
    · subst hr
      simp only [map_zero]
      exact (zero_pow (Nat.ne_of_gt he_pos)).symm
    · have hfr : f r ≠ 0 := fun h => hr (hf_inj (by simpa using h))
      rw [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuation_apply]
      rw [HeightOneSpectrum.intValuationDef, HeightOneSpectrum.intValuationDef]
      rw [if_neg hfr, if_neg hr]
      have hspan_ne : Ideal.span {r} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hr
      have hmap_span : Ideal.span {f r} = Ideal.map f (Ideal.span {r}) := by
        rw [← Set.image_singleton, ← Ideal.map_span]
      rw [hmap_span, hcount _ hspan_ne, ← WithZero.exp_nsmul]
      congr 1
      push_cast
      ring
  have hval : ∀ (x : K), w.valuation E (algebraMap K E x) = (v.valuation K x) ^ e := by
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    rw [map_div₀, map_div₀, map_div₀, div_pow]
    have ha1 : algebraMap K E (algebraMap (𝓞 K) K a) = algebraMap (𝓞 E) E (f a) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) K E, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E]
    have hb1 : algebraMap K E (algebraMap (𝓞 K) K b) = algebraMap (𝓞 E) E (f b) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) K E, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E]
    rw [ha1, hb1]
    simp only [HeightOneSpectrum.valuation_of_algebraMap, hval_int]
  let baseHom : WithVal (v.valuation K) →+* HeightOneSpectrum.adicCompletion E w :=
    (algebraMap E (HeightOneSpectrum.adicCompletion E w)).comp
      ((algebraMap K E).comp (WithVal.equiv (v.valuation K)).toRingHom)
  have hcont : Continuous baseHom := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero (WithVal (v.valuation K)) _).tendsto_iff
      (Valued.hasBasis_nhds_zero (HeightOneSpectrum.adicCompletion E w) _)]
    intro γ _
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hvc_lt : v.intValuation c < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_dvd v c).mpr
        (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc_mem)))
    have hvc_pos : (0 : WithZero (Multiplicative ℤ)) < v.intValuation c := by
      rw [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hc_ne]
      exact WithZero.zero_lt_coe _
    let γ_val : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ_pos : (0 : WithZero (Multiplicative ℤ)) < γ_val := by
      have hne : γ_val ≠ 0 := by simp [γ_val]
      exact pos_iff_ne_zero.mpr hne
    have hvc_le : v.intValuation c ≤ WithZero.exp (-1 : ℤ) := by
      rw [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg hc_ne] at hvc_lt ⊢
      have hpos_cnt : 0 < (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {c})).factors := by
        by_contra h0
        have h0' : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {c})).factors = 0 :=
          Nat.eq_zero_of_not_pos h0
        rw [h0', Nat.cast_zero, neg_zero] at hvc_lt
        exact lt_irrefl (1 : WithZero (Multiplicative ℤ)) hvc_lt
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
    let m : ℤ := Multiplicative.toAdd (WithZero.unzero hγ_pos.ne')
    let k : ℕ := Int.toNat (-m) + 1
    have hk : v.intValuation c ^ k < γ_val := by
      have h1 : v.intValuation c ^ k ≤ WithZero.exp (- (k : ℤ)) := by
        calc v.intValuation c ^ k ≤ (WithZero.exp (-1 : ℤ)) ^ k :=
              pow_le_pow_left₀ (le_of_lt hvc_pos) hvc_le k
          _ = WithZero.exp (- (k : ℤ)) := by
              rw [← WithZero.exp_nsmul]
              congr 1
              simp
      have h2 : (WithZero.exp (- (k : ℤ))) < γ_val := by
        have hγ_eq : γ_val = WithZero.exp m := by
          change γ_val = WithZero.coe (Multiplicative.ofAdd m)
          simp [m]
        rw [hγ_eq]
        exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega))
      exact lt_of_le_of_lt h1 h2
    let ck : K := algebraMap (𝓞 K) K (c ^ k)
    have hck_ne : ck ≠ 0 := by
      simp only [ck, map_pow]
      exact pow_ne_zero k (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hc_ne))
    let ck' : WithVal (v.valuation K) := (WithVal.equiv (v.valuation K)).symm ck
    have hck'_ne : Valued.v.restrict ck' ≠ 0 := by
      intro h
      apply hck_ne
      simpa [ck'] using h
    refine ⟨Units.mk0 (Valued.v.restrict ck') hck'_ne, trivial, fun x hx => ?_⟩
    have hx' : v.valuation K ((WithVal.equiv (v.valuation K)) x) < v.intValuation c ^ k := by
      have h1 : MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict ck') =
          v.intValuation c ^ k := by
        rw [Valuation.embedding_restrict]
        change v.valuation K ck = v.intValuation c ^ k
        simp [ck, map_pow, HeightOneSpectrum.valuation_of_algebraMap]
      have h2 : MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x) =
          v.valuation K ((WithVal.equiv (v.valuation K)) x) :=
        Valuation.embedding_restrict Valued.v x
      rw [← h1, ← h2]
      exact MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hx
    have hx_lt_one : v.valuation K ((WithVal.equiv (v.valuation K)) x) < 1 := by
      have hpow : v.intValuation c ^ k ≤ 1 := pow_le_one₀ (le_of_lt hvc_pos) (le_of_lt hvc_lt)
      exact lt_of_lt_of_le hx' hpow
    have hx_lt_γ : v.valuation K ((WithVal.equiv (v.valuation K)) x) < γ_val := lt_trans hx' hk
    change Valued.v.restrict (baseHom x) < γ.1
    rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt, Valuation.embedding_restrict]
    have hveq : Valued.v (baseHom x) =
        w.valuation E (algebraMap K E ((WithVal.equiv (v.valuation K)) x)) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
    rw [hveq, hval]
    calc (v.valuation K ((WithVal.equiv (v.valuation K)) x)) ^ e
        = (v.valuation K ((WithVal.equiv (v.valuation K)) x)) ^ (e - 1) *
            v.valuation K ((WithVal.equiv (v.valuation K)) x) := by
          rw [← pow_succ]
          congr 1
          omega
      _ ≤ 1 * v.valuation K ((WithVal.equiv (v.valuation K)) x) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le (le_of_lt hx_lt_one)) zero_le
      _ = v.valuation K ((WithVal.equiv (v.valuation K)) x) := one_mul _
      _ < γ_val := hx_lt_γ
  let ext := UniformSpace.Completion.extensionHom baseHom hcont
  let compMap : HeightOneSpectrum.adicCompletion K v →+* HeightOneSpectrum.adicCompletion E w :=
    { toFun := fun z => ext z.toCompletion
      map_one' := by
        have : (1 : HeightOneSpectrum.adicCompletion K v).toCompletion = 1 := rfl
        rw [this, map_one]
      map_mul' := fun a b => by
        have : (a * b).toCompletion = a.toCompletion * b.toCompletion := rfl
        rw [this, map_mul]
      map_zero' := by
        have : (0 : HeightOneSpectrum.adicCompletion K v).toCompletion = 0 := rfl
        rw [this, map_zero]
      map_add' := fun a b => by
        have : (a + b).toCompletion = a.toCompletion + b.toCompletion := rfl
        rw [this, map_add] }
  have hmaps : Set.MapsTo compMap (HeightOneSpectrum.adicCompletionIntegers K v)
      (HeightOneSpectrum.adicCompletionIntegers E w) := by
    let U : Set (HeightOneSpectrum.adicCompletion K v) :=
      ↑(HeightOneSpectrum.adicCompletionIntegers K v)
    let D : Set (HeightOneSpectrum.adicCompletion K v) :=
      Set.range (fun x : WithVal (v.valuation K) => (⟨x⟩ : HeightOneSpectrum.adicCompletion K v))
    have hUopen : IsOpen U := Valued.isOpen_valuationSubring _
    have hDdense : Dense D := by
      intro y
      rw [mem_closure_iff_nhds]
      intro V hV
      rw [nhds_induced] at hV
      obtain ⟨W, hW, hWV⟩ := hV
      have hmem : (y.toCompletion : (v.valuation K).Completion) ∈
          closure (Set.range (UniformSpace.Completion.coe' :
            WithVal (v.valuation K) → (v.valuation K).Completion)) :=
        UniformSpace.Completion.denseRange_coe y.toCompletion
      rw [mem_closure_iff_nhds] at hmem
      obtain ⟨_, hW', x, rfl⟩ := hmem W hW
      exact ⟨⟨↑x⟩, hWV hW', x, rfl⟩
    have hsub : U ⊆ closure (U ∩ D) := by
      intro u hu
      have hcl := hUopen.closure_inter (s := D)
      rw [Set.inter_comm D U] at hcl
      exact hcl ⟨hDdense u, hu⟩
    have hcont_map : Continuous compMap :=
      UniformSpace.Completion.continuous_extension.comp continuous_induced_dom
    have hclosed : IsClosed (HeightOneSpectrum.adicCompletionIntegers E w :
        Set (HeightOneSpectrum.adicCompletion E w)) :=
      AddSubgroup.isClosed_of_isOpen (HeightOneSpectrum.adicCompletionIntegers E w).toAddSubgroup
        (Valued.isOpen_valuationSubring _)
    have hbase : U ∩ D ⊆ compMap ⁻¹'
        (HeightOneSpectrum.adicCompletionIntegers E w :
          Set (HeightOneSpectrum.adicCompletion E w)) := by
      rintro y ⟨hyU, x, rfl⟩
      change compMap ⟨↑x⟩ ∈ HeightOneSpectrum.adicCompletionIntegers E w
      change (⟨↑x⟩ : HeightOneSpectrum.adicCompletion K v) ∈
        HeightOneSpectrum.adicCompletionIntegers K v at hyU
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hyU ⊢
      have hkx : v.valuation K ((WithVal.equiv (v.valuation K)) x) ≤ 1 := by
        have hveqK : Valued.v (HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v)
            (↑((WithVal.equiv (v.valuation K)).symm ((WithVal.equiv (v.valuation K)) x)))) =
            v.valuation K ((WithVal.equiv (v.valuation K)) x) :=
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
        rw [RingEquiv.symm_apply_apply] at hveqK
        rw [← hveqK]
        exact hyU
      have hmap_val : compMap ⟨↑x⟩ =
          algebraMap E (HeightOneSpectrum.adicCompletion E w)
            (algebraMap K E ((WithVal.equiv (v.valuation K)) x)) := by
        change ext (↑x) = _
        exact UniformSpace.Completion.extensionHom_coe baseHom hcont x
      rw [hmap_val]
      change Valued.v (HeightOneSpectrum.adicCompletion.ofCompletion (K := E) (v := w)
        (↑((WithVal.equiv (HeightOneSpectrum.valuation E w)).symm
          (algebraMap K E ((WithVal.equiv (v.valuation K)) x))))) ≤ 1
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hval]
      exact pow_le_one₀ zero_le hkx
    intro y hy
    exact (hclosed.closure_subset_iff.mpr (Set.image_subset_iff.mpr hbase))
      (image_closure_subset_closure_image hcont_map (Set.mem_image_of_mem _ (hsub hy)))
  ⟨compMap, hmaps⟩

noncomputable def finiteAdeleMap (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] : FiniteAdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 E) E :=
  let f : 𝓞 K →+* 𝓞 E := algebraMap (𝓞 K) (𝓞 E)
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply FaithfulSMul.algebraMap_injective K E
    have h1 : algebraMap (𝓞 K) E a = algebraMap (𝓞 E) E (f a) :=
      (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E a).symm
    have h2 : algebraMap (𝓞 K) E b = algebraMap (𝓞 E) E (f b) :=
      (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E b).symm
    have h3 : algebraMap (𝓞 E) E (f a) = algebraMap (𝓞 E) E (f b) := by rw [hab]
    have h4 : algebraMap (𝓞 K) E a = algebraMap (𝓞 K) E b := by rw [h1, h2, h3]
    simpa [IsScalarTower.algebraMap_apply (𝓞 K) K E] using h4
  have hfaithful : FaithfulSMul (𝓞 K) (𝓞 E) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 E)).mpr hf_inj
  have htend : Filter.Tendsto (HeightOneSpectrum.under (𝓞 K) :
      HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K)) Filter.cofinite Filter.cofinite := by
    rw [Filter.tendsto_def]
    intro s hs
    rw [Filter.mem_cofinite] at hs ⊢
    have hpre : (HeightOneSpectrum.under (𝓞 K) ⁻¹' s)ᶜ =
        ⋃ v ∈ sᶜ, { w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 K) = v } := by
      ext w; simp
    rw [hpre]
    refine hs.biUnion fun v _ => ?_
    have hmap_ne : Ideal.map f v.asIdeal ≠ ⊥ :=
      @Ideal.map_ne_bot_of_ne_bot _ _ _ _ _ hfaithful _ v.ne_bot
    let fs := (UniqueFactorizationMonoid.normalizedFactors (Ideal.map f v.asIdeal)).toFinset
    refine Finite.of_injective (f := fun (w : { w : HeightOneSpectrum (𝓞 E) // w.under (𝓞 K) = v }) =>
      (⟨w.1.asIdeal, by
        rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hmap_ne]
        refine ⟨w.1.isPrime, ?_⟩
        rw [Ideal.map_le_iff_le_comap]
        have hcom : Ideal.comap f w.1.asIdeal = v.asIdeal :=
          (HeightOneSpectrum.under_asIdeal (𝓞 K) w.1).symm.trans (congrArg HeightOneSpectrum.asIdeal w.2)
        exact le_of_eq hcom.symm⟩ : fs)) ?_
    intro w₁ w₂ h
    exact Subtype.ext (HeightOneSpectrum.ext (Subtype.ext_iff.mp h))
  RestrictedProduct.mapAlongRingHom _ _ (HeightOneSpectrum.under (𝓞 K)) htend
    (fun w => (adicCompletionMapWithBound w).1)
    (Filter.Eventually.of_forall fun w => (adicCompletionMapWithBound w).2)

noncomputable def adeleMap (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 E) E :=
  RingHom.prodMap (infiniteAdeleMap K E) (finiteAdeleMap K E)

noncomputable def ideleMap (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] : (AdeleRing (𝓞 K) K)ˣ →* (AdeleRing (𝓞 E) E)ˣ :=
  Units.map (adeleMap K E).toMonoidHom

theorem main :
    ∀ (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E],
      Module.finrank K E = 3 →
      ∀ (ν : ContinuousMonoidHom (AdeleRing (𝓞 E) E)ˣ ℂˣ),
        (∀ a : Eˣ, ν (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom a) = 1) →
        (∀ x, ν x ^ 2 = 1) →
        (∀ x : (AdeleRing (𝓞 K) K)ˣ, ν (ideleMap K E x) = 1) →
        ∀ x, ν x = 1 := by
  sorry

end OMA.S_mo_185994

import OMAStatements.S_mo_268719
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

open Polynomial NumberField Ideal UniqueFactorizationMonoid

namespace MO268719Proof

/-- Schur's theorem: every nonconstant integer polynomial has a root modulo arbitrarily large primes. -/
lemma schur_exists_prime_root (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ m : ℤ, (p : ℤ) ∣ f.eval m := by
  by_cases hc : f.eval 0 = 0
  · obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, hp, by omega, 0, by simp [hc]⟩
  · set c : ℤ := f.eval 0
    have hX : Polynomial.X ∣ f - Polynomial.C c := by
      rw [Polynomial.X_dvd_iff]
      simp [c, Polynomial.coeff_zero_eq_eval_zero]
    obtain ⟨h, hh⟩ := hX
    have hf_eq : ∀ x : ℤ, f.eval x = c + x * h.eval x := by
      intro x
      have := congrArg (Polynomial.eval x) hh
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at this
      linarith
    set N : ℤ := (Nat.factorial B : ℤ)
    have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.factorial_pos B)
    have hcN_ne : c * N ≠ 0 := mul_ne_zero hc (ne_of_gt hN_pos)
    have h1 : f - Polynomial.C (-c) ≠ 0 := by
      intro h0
      have hdeg : (f - Polynomial.C (-c)).natDegree = f.natDegree := by
        rw [Polynomial.natDegree_sub_C]
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have h2 : f ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega
    have h3 : f - Polynomial.C c ≠ 0 := by
      intro h0
      have hdeg : (f - Polynomial.C c).natDegree = f.natDegree := by
        rw [Polynomial.natDegree_sub_C]
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    set S : Finset ℤ :=
      (f - Polynomial.C (-c)).roots.toFinset ∪ f.roots.toFinset ∪ (f - Polynomial.C c).roots.toFinset
    have hinf : Set.Infinite (Set.range (fun k : ℤ => k * (c * N))) :=
      Set.infinite_range_of_injective (fun k₁ k₂ hk => mul_right_cancel₀ hcN_ne hk)
    obtain ⟨_, ⟨k, rfl⟩, hkS⟩ := hinf.exists_notMem_finset S
    set m : ℤ := k * (c * N)
    set q : ℤ := 1 + k * N * h.eval m
    have hfm : f.eval m = c * q := by
      rw [hf_eq m]; ring
    have hq_ne : q ≠ -1 ∧ q ≠ 0 ∧ q ≠ 1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro hq
        apply hkS
        simp only [S, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots h1,
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
        left; left; rw [hfm, hq]; ring
      · intro hq
        apply hkS
        simp only [S, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots h2,
          Polynomial.IsRoot.def]
        left; right; rw [hfm, hq]; ring
      · intro hq
        apply hkS
        simp only [S, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots h3,
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
        right; rw [hfm, hq]; ring
    have hq_abs : 1 < q.natAbs := by omega
    set p : ℕ := q.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_q : (p : ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
    have hp_gt : B < p := by
      by_contra hle
      push Not at hle
      have hp_dvd_N : (p : ℤ) ∣ N := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
      have hp_dvd_1 : (p : ℤ) ∣ 1 := by
        have hsub : (p : ℤ) ∣ q - k * N * h.eval m :=
          dvd_sub hp_dvd_q (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd_N k) _)
        simpa [q] using hsub
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_dvd_1
      exact hp.not_dvd_one this
    exact ⟨p, hp, hp_gt, m, hfm ▸ dvd_mul_of_dvd_right hp_dvd_q c⟩

/-- Every number field admits an integral primitive element with nonzero conductor exponent. -/
lemma exists_integral_primitive_exponent_ne_zero (L : Type*) [Field L] [NumberField L] :
    ∃ γ : 𝓞 L, RingOfIntegers.exponent γ ≠ 0 ∧
      (minpoly ℤ γ).natDegree = Module.finrank ℚ L := by
  obtain ⟨γ₀, hγ₀⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m, hm_int⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) γ₀ (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) γ₀))
  have hm_ne_z : (m : ℤ) ≠ 0 := nonZeroDivisors.ne_zero m.2
  have hm_ne : ((m : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr hm_ne_z
  have hm_int' : IsIntegral ℤ (((m : ℤ) : L) * γ₀) := by
    rwa [Submonoid.smul_def, zsmul_eq_mul] at hm_int
  set γ : 𝓞 L := ⟨((m : ℤ) : L) * γ₀, hm_int'⟩
  have hγ_coe : (γ : L) = ((m : ℤ) : L) * γ₀ := rfl
  have hadj_top : Algebra.adjoin ℚ {(γ : L)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (IntermediateField.adjoin ℚ {γ₀}).toSubalgebra := by
      change x ∈ IntermediateField.adjoin ℚ {γ₀}
      rw [hγ₀]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) γ₀)] at hx
    have hγ₀_mem : γ₀ ∈ Algebra.adjoin ℚ {(γ : L)} := by
      have h1 : ((m : ℤ) : ℚ)⁻¹ • (γ : L) = γ₀ := by
        rw [hγ_coe, Algebra.smul_def]
        have hcast : (algebraMap ℚ L) ((m : ℤ) : ℚ)⁻¹ = ((m : ℤ) : L)⁻¹ := by
          rw [map_inv₀, map_intCast]
        rw [hcast, inv_mul_cancel_left₀ hm_ne]
      rw [← h1]
      have hγ_mem : (γ : L) ∈ Algebra.adjoin ℚ {(γ : L)} :=
        Algebra.subset_adjoin (Set.mem_singleton (γ : L))
      exact Subalgebra.smul_mem (Algebra.adjoin ℚ {(γ : L)}) hγ_mem ((m : ℤ) : ℚ)⁻¹
    have hsub : Algebra.adjoin ℚ {γ₀} ≤ Algebra.adjoin ℚ {(γ : L)} :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hγ₀_mem)
    exact hsub hx
  have hdeg : (minpoly ℤ γ).natDegree = Module.finrank ℚ L := by
    have hmin_coe : minpoly ℤ γ = minpoly ℤ (γ : L) :=
      (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 L) L) Subtype.val_injective γ).symm
    have hmin : (minpoly ℤ γ).map (algebraMap ℤ ℚ) = minpoly ℚ (γ : L) := by
      rw [hmin_coe]
      exact (minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) γ.2).symm
    have hdeg1 : (minpoly ℤ γ).natDegree = (minpoly ℚ (γ : L)).natDegree := by
      rw [← hmin, Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
    have hγ_alg : IsAlgebraic ℚ (γ : L) := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (γ : L)
    rw [hdeg1, ← IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral hγ_alg)]
    have htop : IntermediateField.adjoin ℚ {(γ : L)} = ⊤ := by
      rw [eq_top_iff]
      intro x _
      change x ∈ (IntermediateField.adjoin ℚ {(γ : L)}).toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγ_alg, hadj_top]
      trivial
    rw [htop, IntermediateField.finrank_top']
  -- Show exponent γ ≠ 0 by clearing denominators on a finite ℤ-generating set of 𝓞 L
  have hexp : RingOfIntegers.exponent γ ≠ 0 := by
    have hfg : (⊤ : Submodule ℤ (𝓞 L)).FG := Module.Finite.fg_top
    obtain ⟨S, hS⟩ := hfg
    have h_each : ∀ b : 𝓞 L, ∃ d : ℕ, 0 < d ∧ (d : 𝓞 L) * b ∈ Algebra.adjoin ℤ {γ} := by
      intro b
      have hb : (b : L) ∈ Algebra.adjoin ℚ {(γ : L)} := by rw [hadj_top]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
      obtain ⟨p, hp⟩ := hb
      set d : ℕ := p.support.prod (fun i => (p.coeff i).den)
      have hd_pos : 0 < d := Finset.prod_pos (fun i _ => (p.coeff i).pos)
      have hdp : ∀ i, ∃ z : ℤ, (d : ℚ) * p.coeff i = (z : ℚ) := by
        intro i
        by_cases hi : i ∈ p.support
        · have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨(q : ℤ) * (p.coeff i).num, ?_⟩
          rw [hq, Nat.cast_mul, mul_comm ((p.coeff i).den : ℚ), mul_assoc]
          have hmul : ((p.coeff i).den : ℚ) * p.coeff i = (p.coeff i).num :=
            Rat.den_mul_eq_num (p.coeff i)
          rw [hmul]; push_cast; ring
        · simp only [Polynomial.mem_support_iff, not_not] at hi
          exact ⟨0, by simp [hi]⟩
      choose z hz using hdp
      let q : ℤ[X] := ∑ i ∈ p.support, Polynomial.C (z i) * Polynomial.X ^ i
      refine ⟨d, hd_pos, ?_⟩
      have hval : aeval γ q = (d : 𝓞 L) * b := by
        apply Subtype.ext
        have hcoe : ((aeval γ q : 𝓞 L) : L) = ((d : 𝓞 L) * b : 𝓞 L) := by
          simp only [q, map_sum, map_mul, map_pow, aeval_C, aeval_X, algebraMap_int_eq,
            map_natCast, ← RingOfIntegers.coe_eq_algebraMap]
          change aeval (γ : L) p = (b : L) at hp
          rw [← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hzi := congrArg (algebraMap ℚ L) (hz i)
          simp only [map_mul, map_natCast, map_intCast] at hzi
          have hcast : ((Int.castRingHom (𝓞 L) (z i) : 𝓞 L) : L) = ((z i : ℤ) : L) := by
            simp
          rw [hcast, ← mul_assoc, ← hzi]
        exact hcoe
      rw [← hval, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨q, rfl⟩
    choose d hd_pos hd_mem using h_each
    set D : ℕ := S.prod d
    have hD_pos : 0 < D := Finset.prod_pos (fun b _ => hd_pos b)
    have hD_cond : (D : 𝓞 L) ∈ conductor ℤ γ := by
      rw [mem_conductor_iff]
      intro x
      have hx : x ∈ Submodule.span ℤ (S : Set (𝓞 L)) := by rw [hS]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro b hb
        have hdvd : d b ∣ D := Finset.dvd_prod_of_mem d hb
        obtain ⟨q, hq⟩ := hdvd
        have hmul : (D : 𝓞 L) * b = (q : 𝓞 L) * ((d b : 𝓞 L) * b) := by
          rw [hq]; push_cast; ring
        rw [hmul]
        exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ q) (hd_mem b)
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact Subalgebra.add_mem _ hx hy
      · intro r x _ hx
        rw [mul_smul_comm]
        exact Subalgebra.smul_mem _ hx r
    have hne : ({d : ℕ | 0 < d ∧ (d : 𝓞 L) ∈ conductor ℤ γ}).Nonempty :=
      ⟨D, hD_pos, hD_cond⟩
    rw [RingOfIntegers.exponent_eq_sInf]
    exact (Nat.sInf_mem hne).1.ne'
  exact ⟨γ, hexp, hdeg⟩

/-- Over a number field `K`, if `p` is a prime not dividing the conductor exponent of `θ`
and not dividing the discriminant-Bézout constant `D` of `minpoly ℤ θ`, then every prime ideal
of `𝓞 K` above `p` has ramification index `1`. -/
lemma ramificationIdx_eq_one_of_coprime_mod {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) {p : ℕ} [Fact p.Prime] (hp_exp : ¬ p ∣ RingOfIntegers.exponent θ)
    (hsep : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).Separable)
    (P : Ideal (𝓞 K)) (hP : P ∈ primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) :
    Ideal.ramificationIdx P ℤ = 1 := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (θ := θ) (p := p) hp_exp
  let Q := e ⟨P, hP⟩
  have hP_eq : P = (e.symm Q : Ideal (𝓞 K)) := by simp [Q]
  rw [hP_eq, NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' hp_exp Q.prop]
  let q : (ZMod p)[X] := Q.1
  let fp : (ZMod p)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  change multiplicity q fp = 1
  have hQ_mem : q ∈ normalizedFactors fp := Multiset.mem_toFinset.mp Q.prop
  have hne0 : fp ≠ 0 := Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral)
  have hQ_irr : Irreducible q := (Polynomial.mem_normalizedFactors_iff hne0).mp hQ_mem |>.1
  have hQ_dvd : q ∣ fp := (Polynomial.mem_normalizedFactors_iff hne0).mp hQ_mem |>.2.2
  have hQ_not_sq : ¬ q ^ 2 ∣ fp := by
    intro hsq
    obtain ⟨r, hr⟩ := hsq
    obtain ⟨a, b, hab⟩ := hsep
    have hdvd_d : q ∣ Polynomial.derivative fp := by
      have hderiv : Polynomial.derivative fp =
          q * (2 * Polynomial.derivative q * r + q * Polynomial.derivative r) := by
        rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Polynomial.C_ofNat]
        ring
      exact ⟨2 * Polynomial.derivative q * r + q * Polynomial.derivative r, hderiv⟩
    have hdvd1 : q ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hQ_dvd a) (dvd_mul_of_dvd_right hdvd_d b)
    exact hQ_irr.not_isUnit (isUnit_of_dvd_one hdvd1)
  have hfin_mult : FiniteMultiplicity q fp :=
    FiniteMultiplicity.of_not_isUnit hQ_irr.not_isUnit hne0
  have hge1 : 1 ≤ multiplicity q fp :=
    (hfin_mult.pow_dvd_iff_le_multiplicity).mp (by rw [pow_one]; exact hQ_dvd)
  have hlt2 : multiplicity q fp < 2 := by
    by_contra hge2
    push Not at hge2
    exact hQ_not_sq (pow_dvd_of_le_multiplicity hge2)
  omega

/-- For a prime `p` and a maximal ideal `P` of `𝓞 K` lying over `(p : ℤ)` with ramification index 1,
the `P`-adic multiplicity of `(n : 𝓞 K)` for nonzero `n : ℤ` equals `n.natAbs.factorization p`. -/
lemma count_span_int_eq_factorization {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    [Ideal.LiesOver P (Ideal.span {(p : ℤ)})]
    (he : Ideal.ramificationIdx P ℤ = 1) (n : ℤ) (hn : n ≠ 0) :
    Multiset.count P (normalizedFactors (Ideal.span {(n : 𝓞 K)})) = n.natAbs.factorization p := by
  have hp : p.Prime := Fact.out
  have hP_ne : P ≠ ⊥ := by
    intro hbot
    have hmem_z : (p : ℤ) ∈ Ideal.under ℤ P := by
      rw [← Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)})]
      exact Ideal.subset_span rfl
    have hmem : (p : 𝓞 K) ∈ P := by simpa [Ideal.under, Ideal.mem_comap] using hmem_z
    rw [hbot, Ideal.mem_bot] at hmem
    exact hp.ne_zero (Nat.cast_eq_zero.mp hmem)
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP_ne (Ideal.IsMaximal.isPrime' P)
  have hspan_abs : Ideal.span {(n : 𝓞 K)} = Ideal.span {(n.natAbs : 𝓞 K)} := by
    rcases Int.natAbs_eq n with h | h
    · have : (n : 𝓞 K) = (n.natAbs : 𝓞 K) := by
        simpa using congrArg (Int.cast (R := 𝓞 K)) h
      rw [this]
    · have : (n : 𝓞 K) = -(n.natAbs : 𝓞 K) := by
        simpa using congrArg (Int.cast (R := 𝓞 K)) h
      rw [this, Ideal.span_singleton_neg]
  rw [hspan_abs]
  set k := n.natAbs.factorization p
  set t := ordCompl[p] n.natAbs
  have hnat_ne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hdecomp : n.natAbs = p ^ k * t := (Nat.ordProj_mul_ordCompl_eq_self n.natAbs p).symm
  have ht_ndvd : ¬ p ∣ t := Nat.not_dvd_ordCompl hp hnat_ne
  have ht_ne : (t : 𝓞 K) ≠ 0 := by
    have : t ≠ 0 := Nat.ordCompl_pos p hnat_ne |>.ne'
    exact_mod_cast this
  have hpk_ne : ((p : 𝓞 K) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have hspan_mul : Ideal.span {(n.natAbs : 𝓞 K)} =
      Ideal.span {(p : 𝓞 K)} ^ k * Ideal.span {(t : 𝓞 K)} := by
    rw [hdecomp, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_pow]
  rw [hspan_mul]
  have hI1 : Ideal.span {(p : 𝓞 K)} ^ k ≠ ⊥ := by
    rw [Ideal.span_singleton_pow]; exact mt Ideal.span_singleton_eq_bot.mp hpk_ne
  have hI2 : Ideal.span {(t : 𝓞 K)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ht_ne
  rw [normalizedFactors_mul hI1 hI2, Multiset.count_add]
  have hcount_t : Multiset.count P (normalizedFactors (Ideal.span {(t : 𝓞 K)})) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hP_dvd : P ∣ Ideal.span {(t : 𝓞 K)} := dvd_of_mem_normalizedFactors hmem
    have ht_in_P : (t : 𝓞 K) ∈ P := Ideal.le_of_dvd hP_dvd (Ideal.subset_span rfl)
    have ht_in_p : (t : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      rw [Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)})]
      simpa [Ideal.under, Ideal.mem_comap] using ht_in_P
    rw [Ideal.mem_span_singleton] at ht_in_p
    exact ht_ndvd (Int.natCast_dvd_natCast.mp ht_in_p)
  have hcount_p : Multiset.count P (normalizedFactors (Ideal.span {(p : 𝓞 K)})) = 1 := by
    have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 K)} := by
      simp [Ideal.map_span]
    have hne : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
      rw [hmap]; exact mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hp.ne_zero)
    have he' := IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) P hne
    rw [he] at he'
    have hmult : multiplicity P (Ideal.span {(p : 𝓞 K)}) = 1 := by
      rw [← hmap]; exact he'.symm
    have hcnt : Multiset.count P (normalizedFactors (Ideal.span {(p : 𝓞 K)})) = 1 := by
      have hIp_ne : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hp.ne_zero)
      have hP_dvd : P ∣ Ideal.span {(p : 𝓞 K)} := by
        have h1 : 1 ≤ multiplicity P (Ideal.span {(p : 𝓞 K)}) := by omega
        simpa using pow_dvd_of_le_multiplicity h1
      have hge1 : 1 ≤ Multiset.count P (normalizedFactors (Ideal.span {(p : 𝓞 K)})) := by
        obtain ⟨Q, hQ_mem, hQP⟩ := exists_mem_normalizedFactors_of_dvd hIp_ne hP_prime.irreducible hP_dvd
        have hQ_eq : Q = P := (associated_iff_eq.mp hQP).symm
        exact Multiset.one_le_count_iff_mem.mpr (hQ_eq ▸ hQ_mem)
      have hlt2 : Multiset.count P (normalizedFactors (Ideal.span {(p : 𝓞 K)})) < 2 := by
        by_contra hge2
        push Not at hge2
        have hpow_dvd : P ^ 2 ∣ Ideal.span {(p : 𝓞 K)} := by
          have hprod := prod_normalizedFactors hIp_ne
          have hsub : Multiset.replicate (Multiset.count P (normalizedFactors (Ideal.span {(p : 𝓞 K)}))) P ≤
              normalizedFactors (Ideal.span {(p : 𝓞 K)}) := Multiset.le_count_iff_replicate_le.mp le_rfl
          obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hsub
          have := congrArg Multiset.prod hs
          rw [Multiset.prod_add, Multiset.prod_replicate] at this
          exact dvd_trans (pow_dvd_pow P hge2) (dvd_trans ⟨s.prod, this⟩ (Associated.dvd hprod))
        have hfin_m : FiniteMultiplicity P (Ideal.span {(p : 𝓞 K)}) :=
          FiniteMultiplicity.of_not_isUnit hP_prime.not_isUnit hIp_ne
        have h2le : 2 ≤ multiplicity P (Ideal.span {(p : 𝓞 K)}) :=
          hfin_m.pow_dvd_iff_le_multiplicity.mp hpow_dvd
        omega
      omega
    exact hcnt
  rw [hcount_t, add_zero, normalizedFactors_pow, Multiset.count_nsmul, hcount_p, mul_one]

end MO268719Proof

open MO268719Proof

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_268719.main := by
  intro K _ _ _ a ha hform
  by_contra hfin
  have hfin_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hfin_gt : 1 < Module.finrank ℚ K := by omega
  -- Step 1: Clear denominator of a so WLOG a ∈ 𝓞 K with a ≠ 0
  obtain ⟨d₀, hd₀_int⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) a (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a))
  have hd₀_ne_z : (d₀ : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d₀.2
  have hd₀_ne : ((d₀ : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hd₀_ne_z
  have hd₀_int' : IsIntegral ℤ (((d₀ : ℤ) : K) * a) := by
    rwa [Submonoid.smul_def, zsmul_eq_mul] at hd₀_int
  set a_int : 𝓞 K := ⟨((d₀ : ℤ) : K) * (((d₀ : ℤ) : K) * a),
    (isIntegral_intCast (R := ℤ) (n := (d₀ : ℤ))).mul hd₀_int'⟩
  have ha_int_ne : a_int ≠ 0 := by
    intro h0
    have h1 : ((d₀ : ℤ) : K) * (((d₀ : ℤ) : K) * a) = 0 := congrArg Subtype.val h0
    exact ha (mul_left_cancel₀ hd₀_ne (mul_left_cancel₀ hd₀_ne (by simpa using h1)))
  have hform_int : ∀ (x : 𝓞 K),
      (∀ σ : K →+* ℝ, 0 < σ ((x : K) ^ 2 - (a_int : K))) →
      ∃ (r : ℚ) (k : K), ((x : K) ^ 2 - (a_int : K)) = (r : K) * k ^ 2 := by
    intro x hpos
    have heq : (x : K) ^ 2 - (a_int : K) = (x : K) ^ 2 - a * ((d₀ : ℤ) : K) ^ 2 := by
      change (x : K) ^ 2 - ((d₀ : ℤ) : K) * (((d₀ : ℤ) : K) * a) = _
      ring
    rw [heq] at hpos ⊢
    exact hform (x : K) ((d₀ : ℤ) : K) (Or.inl hpos)
  -- Step 2: Construct L = SplittingField (X^2 - C (a_int : K)) with s ∈ 𝓞 L, s^2 = a_int
  set P_sq : K[X] := Polynomial.X ^ 2 - Polynomial.C (a_int : K)
  let L := P_sq.SplittingField
  have : NumberField L := {
    to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    to_finiteDimensional := Module.Finite.trans K L
  }
  have hP_deg : P_sq.natDegree = 2 := by
    simp [P_sq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  have hP_map_ne : P_sq.map (algebraMap K L) ≠ 0 := by
    intro h0
    have hdeg := Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective (p := P_sq)
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard_roots : (P_sq.map (algebraMap K L)).roots.card = 2 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots (Polynomial.SplittingField.splits P_sq) |>.symm,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hP_deg]
  obtain ⟨s₀, hs₀_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (P_sq.map (algebraMap K L)).roots.card)
  have hs₀ : (P_sq.map (algebraMap K L)).IsRoot s₀ := (Polynomial.mem_roots hP_map_ne).mp hs₀_mem
  have hs₀_sq : s₀ ^ 2 = algebraMap K L (a_int : K) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hs₀
    exact sub_eq_zero.mp hs₀
  have hs₀_int : IsIntegral ℤ s₀ := by
    have hpow : IsIntegral ℤ (s₀ ^ 2) := by
      rw [hs₀_sq]
      exact a_int.2.map (IsScalarTower.toAlgHom ℤ K L)
    exact IsIntegral.of_pow (by omega : 0 < 2) hpow
  set s : 𝓞 L := ⟨s₀, hs₀_int⟩
  have hs_sq : s ^ 2 = algebraMap (𝓞 K) (𝓞 L) a_int := by
    apply Subtype.ext
    change s₀ ^ 2 = algebraMap K L (a_int : K)
    exact hs₀_sq
  -- Step 3: Primitive elements θ ∈ 𝓞 K and γ ∈ 𝓞 L
  obtain ⟨θ, hθ_exp, hθ_deg⟩ := exists_integral_primitive_exponent_ne_zero K
  obtain ⟨γ, hγ_exp, hγ_deg⟩ := exists_integral_primitive_exponent_ne_zero L
  have hγ_deg_pos : 0 < (minpoly ℤ γ).natDegree := by
    rw [hγ_deg]; exact Module.finrank_pos
  -- Step 4: Separability Bezout constant D > 0 for f = minpoly ℤ θ
  set f : ℤ[X] := minpoly ℤ θ
  have hf_map : f.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : K) := by
    have hmin_coe : minpoly ℤ θ = minpoly ℤ (θ : K) :=
      (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) Subtype.val_injective θ).symm
    rw [show f = minpoly ℤ θ from rfl, hmin_coe]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) θ.2).symm
  have hfQ_sep : (minpoly ℚ (θ : K)).Separable :=
    (minpoly.irreducible (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (θ : K)))).separable
  obtain ⟨AQ, BQ, hABQ⟩ := hfQ_sep
  set D : ℕ := AQ.support.prod (fun i => (AQ.coeff i).den) * BQ.support.prod (fun i => (BQ.coeff i).den)
  have hD_pos : 0 < D :=
    mul_pos (Finset.prod_pos fun i _ => (AQ.coeff i).pos) (Finset.prod_pos fun i _ => (BQ.coeff i).pos)
  have hclear : ∀ R : ℚ[X], (∀ i ∈ R.support, (R.coeff i).den ∣ D) →
      ∃ Rz : ℤ[X], Rz.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * R := by
    intro R hR
    have hcoeff : ∀ i, ∃ z : ℤ, (D : ℚ) * R.coeff i = (z : ℚ) := by
      intro i
      by_cases hi : i ∈ R.support
      · obtain ⟨q, hq⟩ := hR i hi
        refine ⟨(q : ℤ) * (R.coeff i).num, ?_⟩
        rw [hq, Nat.cast_mul, mul_comm ((R.coeff i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
        push_cast; ring
      · simp only [Polynomial.mem_support_iff, not_not] at hi
        exact ⟨0, by simp [hi]⟩
    choose z hz using hcoeff
    refine ⟨∑ i ∈ R.support, Polynomial.C (z i) * Polynomial.X ^ i, ?_⟩
    ext i
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hi : i ∈ R.support
    · rw [if_pos hi]; exact (hz i).symm
    · rw [if_neg hi]
      simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  obtain ⟨Az, hAz⟩ := hclear AQ (fun i hi => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _)
  obtain ⟨Bz, hBz⟩ := hclear BQ (fun i hi => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _)
  have hABz : Az * f + Bz * Polynomial.derivative f = Polynomial.C (D : ℤ) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, hAz, hBz, hf_map]
    calc Polynomial.C (D : ℚ) * AQ * minpoly ℚ (θ : K) +
          Polynomial.C (D : ℚ) * BQ * Polynomial.derivative (minpoly ℚ (θ : K))
        = Polynomial.C (D : ℚ) * (AQ * minpoly ℚ (θ : K) + BQ * Polynomial.derivative (minpoly ℚ (θ : K))) := by ring
      _ = Polynomial.C (D : ℚ) := by rw [hABQ, mul_one]
  -- Step 5: Pick prime p via Schur's theorem on minpoly ℤ γ
  set Na : ℕ := (Algebra.norm ℤ a_int).natAbs
  set B : ℕ := max 2 (max (RingOfIntegers.exponent θ) (max (RingOfIntegers.exponent γ) (max D Na)))
  obtain ⟨p, hp_prime, hp_gt, m, hm_dvd⟩ := schur_exists_prime_root (minpoly ℤ γ) hγ_deg_pos B
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_exp_θ : ¬ p ∣ RingOfIntegers.exponent θ := by
    intro h
    have hle : p ≤ RingOfIntegers.exponent θ := Nat.le_of_dvd (Nat.pos_of_ne_zero hθ_exp) h
    have : RingOfIntegers.exponent θ < p :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp_gt
    omega
  have hp_exp_γ : ¬ p ∣ RingOfIntegers.exponent γ := by
    intro h
    have hle : p ≤ RingOfIntegers.exponent γ := Nat.le_of_dvd (Nat.pos_of_ne_zero hγ_exp) h
    have : RingOfIntegers.exponent γ < p :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hp_gt
    omega
  have hp_ndvd_D : ¬ p ∣ D := by
    intro h
    have hle : p ≤ D := Nat.le_of_dvd hD_pos h
    have : D < p :=
      lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hp_gt
    omega
  have hNa_pos : 0 < Na := by
    rw [Int.natAbs_pos]
    exact Algebra.norm_ne_zero_iff.mpr ha_int_ne
  have hp_ndvd_Na : ¬ p ∣ Na := by
    intro h
    have hle : p ≤ Na := Nat.le_of_dvd hNa_pos h
    have : Na < p :=
      lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hp_gt
    omega
  -- f mod p is separable
  have hf_sep_mod : (f.map (Int.castRingHom (ZMod p))).Separable := by
    have hD_ne : (D : ZMod p) ≠ 0 := by
      intro h0
      exact hp_ndvd_D ((ZMod.natCast_eq_zero_iff D p).mp h0)
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hABz
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at hmap
    have hmap' : Az.map (Int.castRingHom (ZMod p)) * f.map (Int.castRingHom (ZMod p)) +
        Bz.map (Int.castRingHom (ZMod p)) * Polynomial.derivative (f.map (Int.castRingHom (ZMod p))) =
        Polynomial.C (D : ZMod p) := by
      simpa [map_natCast] using hmap
    refine ⟨Polynomial.C (D : ZMod p)⁻¹ * Az.map (Int.castRingHom (ZMod p)),
      Polynomial.C (D : ZMod p)⁻¹ * Bz.map (Int.castRingHom (ZMod p)), ?_⟩
    calc Polynomial.C (D : ZMod p)⁻¹ * Az.map (Int.castRingHom (ZMod p)) * f.map (Int.castRingHom (ZMod p)) +
          Polynomial.C (D : ZMod p)⁻¹ * Bz.map (Int.castRingHom (ZMod p)) *
            Polynomial.derivative (f.map (Int.castRingHom (ZMod p)))
        = Polynomial.C (D : ZMod p)⁻¹ *
            (Az.map (Int.castRingHom (ZMod p)) * f.map (Int.castRingHom (ZMod p)) +
             Bz.map (Int.castRingHom (ZMod p)) * Polynomial.derivative (f.map (Int.castRingHom (ZMod p)))) := by ring
      _ = Polynomial.C (D : ZMod p)⁻¹ * Polynomial.C (D : ZMod p) := by rw [hmap']
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hD_ne, Polynomial.C_1]
  -- Step 6: Build ψ : 𝓞 L →+* ZMod p from root m of minpoly ℤ γ mod p
  have hroot_mod : ((minpoly ℤ γ).map (Int.castRingHom (ZMod p))).eval (m : ZMod p) = 0 := by
    rw [Polynomial.eval_map]
    have hhom := (Polynomial.hom_eval₂ (minpoly ℤ γ) (RingHom.id ℤ) (Int.castRingHom (ZMod p)) m).symm
    rw [RingHom.comp_id] at hhom
    have hev : Polynomial.eval₂ (RingHom.id ℤ) m (minpoly ℤ γ) = (minpoly ℤ γ).eval m := rfl
    rw [hev] at hhom
    have hcast : (Int.castRingHom (ZMod p)) m = (m : ZMod p) := rfl
    rw [← hcast, hhom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((minpoly ℤ γ).eval m) p).mpr hm_dvd
  let ev : (ZMod p)[X] ⧸ Ideal.span {(minpoly ℤ γ).map (Int.castRingHom (ZMod p))} →+* ZMod p :=
    Ideal.Quotient.lift _ (Polynomial.evalRingHom (m : ZMod p)) fun q hq => by
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      simp [hroot_mod]
  let ψ : 𝓞 L →+* ZMod p :=
    ev.comp ((RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp_exp_γ).symm.toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 L)})))
  let φ : 𝓞 K →+* ZMod p := ψ.comp (algebraMap (𝓞 K) (𝓞 L))
  have hφ_surj : Function.Surjective φ := by
    intro z
    exact ⟨(z.val : 𝓞 K), by simp⟩
  set p₁ : Ideal (𝓞 K) := RingHom.ker φ
  have hp₁_max : p₁.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ_surj
  have hp₁_over : Ideal.LiesOver p₁ (Ideal.span {(p : ℤ)}) := by
    constructor
    ext z
    simp only [Ideal.mem_comap, p₁, RingHom.mem_ker, algebraMap_int_eq, eq_intCast, map_intCast,
      Ideal.mem_span_singleton]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp₁_mem : p₁ ∈ primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
    ⟨Ideal.IsMaximal.isPrime' p₁, hp₁_over⟩
  have hp₁_e : Ideal.ramificationIdx p₁ ℤ = 1 :=
    ramificationIdx_eq_one_of_coprime_mod θ hp_exp_θ hf_sep_mod p₁ hp₁_mem
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp₁_f : Ideal.inertiaDeg p₁ ℤ = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)})]
    let : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
    have e1 : 𝓞 K ⧸ p₁ ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hφ_surj
    let : Fintype (𝓞 K ⧸ p₁) := Fintype.ofEquiv (ZMod p) e1.symm.toEquiv
    let : Fintype (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
      Fintype.ofEquiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
    have hcard : Fintype.card (𝓞 K ⧸ p₁) = p := by
      rw [Fintype.card_congr e1.toEquiv, ZMod.card]
    have hcard0 : Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
      rw [Fintype.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, ZMod.card]
    have hpow := Module.card_eq_pow_finrank (K := ℤ ⧸ Ideal.span {(p : ℤ)}) (V := 𝓞 K ⧸ p₁)
    rw [hcard, hcard0] at hpow
    have h1 : p ^ 1 = p ^ Module.finrank (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 K ⧸ p₁) := by
      simpa using hpow
    exact (Nat.pow_right_injective hp_prime.two_le h1).symm
  -- Find a second prime ideal p₂ ≠ p₁ over (p : ℤ)
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hfin_OK : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K := by
    exact NumberField.RingOfIntegers.rank K
  have hp₂_exists : ∃ p₂ ∈ primesOver (Ideal.span {(p : ℤ)}) (𝓞 K), p₂ ≠ p₁ := by
    by_contra hno
    push Not at hno
    have hsum1 : ∑ Q : primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
        Ideal.ramificationIdx (Q : Ideal (𝓞 K)) ℤ * Ideal.inertiaDeg (Q : Ideal (𝓞 K)) ℤ = 1 := by
      let huniq : Unique (primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) :=
        { default := ⟨p₁, hp₁_mem⟩
          uniq := fun Q => Subtype.ext (hno Q.1 Q.2) }
      rw [Fintype.sum_unique]
      change Ideal.ramificationIdx p₁ ℤ * Ideal.inertiaDeg p₁ ℤ = 1
      rw [hp₁_e, hp₁_f, mul_one]
    omega
  obtain ⟨p₂, hp₂_mem, hp₂_ne⟩ := hp₂_exists
  have hp₂_over : Ideal.LiesOver p₂ (Ideal.span {(p : ℤ)}) := hp₂_mem.2
  have hp₂_ne_bot : p₂ ≠ ⊥ := by
    intro hbot
    have hmem_z : (p : ℤ) ∈ Ideal.under ℤ p₂ := by
      rw [← hp₂_over.over]; exact Ideal.subset_span rfl
    have hmem : (p : 𝓞 K) ∈ p₂ := by simpa [Ideal.under, Ideal.mem_comap] using hmem_z
    rw [hbot, Ideal.mem_bot] at hmem
    exact hp_prime.ne_zero (Nat.cast_eq_zero.mp hmem)
  have hp₂_max : p₂.IsMaximal := hp₂_mem.1.isMaximal hp₂_ne_bot
  have hp₂_e : Ideal.ramificationIdx p₂ ℤ = 1 :=
    ramificationIdx_eq_one_of_coprime_mod θ hp_exp_θ hf_sep_mod p₂ hp₂_mem
  -- Check a_int ∉ p₁ and a_int ∉ p₂
  have ha_not_in : ∀ P : Ideal (𝓞 K), P.IsMaximal → Ideal.LiesOver P (Ideal.span {(p : ℤ)}) →
      a_int ∉ P := by
    intro P hPmax hPover haP
    have hp_in_P : (p : 𝓞 K) ∈ P := by
      have hmem_z : (p : ℤ) ∈ Ideal.under ℤ P := by
        rw [← hPover.over]; exact Ideal.subset_span rfl
      simpa [Ideal.under, Ideal.mem_comap] using hmem_z
    have hdvd_a : Ideal.absNorm P ∣ Na := by
      have h1 := Ideal.absNorm_dvd_norm_of_mem haP
      exact Int.natCast_dvd.mp (by simpa [Na] using h1)
    have hdvd_p : Ideal.absNorm P ∣ p ^ Module.finrank ℤ (𝓞 K) := by
      have h1 := Ideal.absNorm_dvd_norm_of_mem hp_in_P
      have hnorm_p : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
        rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap]
      rw [hnorm_p] at h1
      exact Int.natCast_dvd_natCast.mp (by simpa using h1)
    have hne1 : Ideal.absNorm P ≠ 1 := by
      intro h1
      exact hPmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hp_dvd_abs : p ∣ Ideal.absNorm P := by
      have hq_prime : (Ideal.absNorm P).minFac.Prime := Nat.minFac_prime hne1
      have hq_dvd_p : (Ideal.absNorm P).minFac ∣ p :=
        hq_prime.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd _) hdvd_p)
      have hq_eq : (Ideal.absNorm P).minFac = p := (hp_prime.eq_one_or_self_of_dvd _ hq_dvd_p).resolve_left hq_prime.ne_one
      exact hq_eq ▸ Nat.minFac_dvd _
    exact hp_ndvd_Na (dvd_trans hp_dvd_abs hdvd_a)
  have ha_not_p₁ : a_int ∉ p₁ := ha_not_in p₁ hp₁_max hp₁_over
  have ha_not_p₂ : a_int ∉ p₂ := ha_not_in p₂ hp₂_max hp₂_over
  -- Step 7: Square root u mod p₁, lift to u' with u'^2 - a_int ∈ p₁ \ p₁^2
  set u : 𝓞 K := ((ψ s).val : 𝓞 K)
  have hu_sq : u ^ 2 - a_int ∈ p₁ := by
    change φ (u ^ 2 - a_int) = 0
    have hφu : φ u = ψ s := by simp [u]
    have hφa : φ a_int = ψ (algebraMap (𝓞 K) (𝓞 L) a_int) := rfl
    rw [map_sub, map_pow, hφu, hφa, ← hs_sq, map_pow, sub_self]
  have hu_not_p₁ : u ∉ p₁ := by
    intro hu
    have h1 : a_int = u * u - (u ^ 2 - a_int) := by ring
    exact ha_not_p₁ (by rw [h1]; exact p₁.sub_mem (p₁.mul_mem_left u hu) hu_sq)
  have hp₁_ne_bot : p₁ ≠ ⊥ := by
    intro hbot
    have hp_in : (p : 𝓞 K) ∈ p₁ := by
      change φ (p : 𝓞 K) = 0; simp
    rw [hbot, Ideal.mem_bot] at hp_in
    exact hp_prime.ne_zero (Nat.cast_eq_zero.mp hp_in)
  have hp₁_sq_lt : p₁ ^ 2 < p₁ := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by omega)) ?_
    intro heq
    have hmul : p₁ * p₁ = p₁ * ⊤ := by simpa [pow_two] using heq
    have := mul_left_cancel₀ hp₁_ne_bot hmul
    exact hp₁_max.ne_top this
  obtain ⟨π₁, hπ₁_in, hπ₁_not_sq⟩ := SetLike.exists_of_lt hp₁_sq_lt
  have h2_not_p₁ : (2 : 𝓞 K) ∉ p₁ := by
    intro h2
    have h2z : (2 : ZMod p) = 0 := by
      have hφ2 : φ (2 : 𝓞 K) = 0 := h2
      rw [← map_ofNat φ 2]
      exact hφ2
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have := Nat.le_of_dvd (by omega) this
    omega
  set u' : 𝓞 K := if u ^ 2 - a_int ∈ p₁ ^ 2 then u + π₁ else u
  have hu'_in : u' ^ 2 - a_int ∈ p₁ := by
    by_cases hsq : u ^ 2 - a_int ∈ p₁ ^ 2
    · simp only [u', if_pos hsq]
      have : (u + π₁) ^ 2 - a_int = (u ^ 2 - a_int) + (2 * u + π₁) * π₁ := by ring
      rw [this]
      exact p₁.add_mem hu_sq (p₁.mul_mem_left _ hπ₁_in)
    · simp only [u', if_neg hsq]; exact hu_sq
  have hu'_not_sq : u' ^ 2 - a_int ∉ p₁ ^ 2 := by
    by_cases hsq : u ^ 2 - a_int ∈ p₁ ^ 2
    · simp only [u', if_pos hsq]
      intro hmem
      have hπ₁_sq : π₁ ^ 2 ∈ p₁ ^ 2 := by
        rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hπ₁_in hπ₁_in
      have hdiff : (2 : 𝓞 K) * u * π₁ ∈ p₁ ^ 2 := by
        have : (2 : 𝓞 K) * u * π₁ = ((u + π₁) ^ 2 - a_int) - (u ^ 2 - a_int) - π₁ ^ 2 := by ring
        rw [this]
        exact (p₁ ^ 2).sub_mem ((p₁ ^ 2).sub_mem hmem hsq) hπ₁_sq
      have h2u_not : (2 : 𝓞 K) * u ∉ p₁ := fun h =>
        (hp₁_max.isPrime.mem_or_mem h).elim h2_not_p₁ hu_not_p₁
      have hcop : IsCoprime (Ideal.span {(2 : 𝓞 K) * u}) (p₁ ^ 2) := by
        refine IsCoprime.pow_right ?_
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have hne' : p₁ ⊔ Ideal.span {(2 : 𝓞 K) * u} ≠ ⊤ := by rwa [sup_comm]
        have hle : p₁ ⊔ Ideal.span {(2 : 𝓞 K) * u} = p₁ :=
          (hp₁_max.eq_of_le hne' le_sup_left).symm
        have hmem2 : (2 : 𝓞 K) * u ∈ p₁ := by
          rw [← hle]
          exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        exact h2u_not hmem2
      have hπ₁_dvd : p₁ ^ 2 ∣ Ideal.span {(2 : 𝓞 K) * u} * Ideal.span {π₁} := by
        rw [Ideal.span_singleton_mul_span_singleton]
        exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hdiff))
      have hπ₁_dvd' : p₁ ^ 2 ∣ Ideal.span {π₁} :=
        (hcop.symm.dvd_of_dvd_mul_left hπ₁_dvd)
      exact hπ₁_not_sq (Ideal.le_of_dvd hπ₁_dvd' (Ideal.subset_span rfl))
    · simp only [u', if_neg hsq]; exact hsq
  -- CRT between p₁^2 and p₂
  have hcop12 : IsCoprime (p₁ ^ 2) p₂ := by
    refine IsCoprime.pow_left ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact hp₁_max.coprime_of_ne hp₂_max hp₂_ne.symm
  obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := Submodule.mem_sup.mp
    (show (1 : 𝓞 K) ∈ p₁ ^ 2 ⊔ p₂ by rw [Ideal.isCoprime_iff_sup_eq.mp hcop12]; trivial)
  set x₀ : 𝓞 K := e₂ * u'
  -- Choose M : ℕ large enough that x = x₀ + p^2 * M makes x^2 - a_int totally positive
  set B_real : ℝ := ∑ σ : K →+* ℝ, (|σ (x₀ : K)| + |σ (a_int : K)| + 2)
  obtain ⟨M, hM⟩ := exists_nat_gt B_real
  set x : 𝓞 K := x₀ + (p : 𝓞 K) ^ 2 * (M : 𝓞 K)
  set c : 𝓞 K := x ^ 2 - a_int
  have hc_pos : ∀ σ : K →+* ℝ, 0 < σ (c : K) := by
    intro σ
    have hB : |σ (x₀ : K)| + |σ (a_int : K)| + 2 ≤ B_real :=
      Finset.single_le_sum (f := fun τ : K →+* ℝ => |τ (x₀ : K)| + |τ (a_int : K)| + 2)
        (fun τ _ => by positivity) (Finset.mem_univ σ)
    have hp2_ge : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
      nlinarith
    have hM_ge : |σ (x₀ : K)| + |σ (a_int : K)| + 2 < (M : ℝ) := lt_of_le_of_lt hB hM
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hσx : σ (x : K) = σ (x₀ : K) + (p : ℝ) ^ 2 * (M : ℝ) := by
      simp [x]
    have hσc : σ (c : K) = (σ (x : K)) ^ 2 - σ (a_int : K) := by
      simp [c]
    have hx_gt : |σ (a_int : K)| + 1 < σ (x : K) := by
      have h1 : -|σ (x₀ : K)| ≤ σ (x₀ : K) := neg_abs_le _
      have h2 : (M : ℝ) ≤ (p : ℝ) ^ 2 * (M : ℝ) := by nlinarith
      linarith
    have habs_a : σ (a_int : K) ≤ |σ (a_int : K)| := le_abs_self _
    have habs_nn : 0 ≤ |σ (a_int : K)| := abs_nonneg _
    rw [hσc]
    nlinarith
  have hp_in_p₁ : (p : 𝓞 K) ∈ p₁ := by change φ (p : 𝓞 K) = 0; simp
  have hp_in_p₂ : (p : 𝓞 K) ∈ p₂ := by
    have : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    have hover := hp₂_over.over
    rw [hover] at this
    simpa [Ideal.under, Ideal.mem_comap] using this
  have hx_sub_u' : x - u' ∈ p₁ ^ 2 := by
    have h1 : x - u' = (-e₁) * u' + (p : 𝓞 K) ^ 2 * (M : 𝓞 K) := by
      have : e₂ = 1 - e₁ := eq_sub_of_add_eq' he12
      simp only [x, x₀, this]; ring
    have hp_sq_in : (p : 𝓞 K) ^ 2 ∈ p₁ ^ 2 := by
      rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hp_in_p₁ hp_in_p₁
    rw [h1]
    exact (p₁ ^ 2).add_mem ((p₁ ^ 2).mul_mem_right u' ((p₁ ^ 2).neg_mem he₁))
      ((p₁ ^ 2).mul_mem_right _ hp_sq_in)
  have hc_sub : c - (u' ^ 2 - a_int) ∈ p₁ ^ 2 := by
    have : c - (u' ^ 2 - a_int) = (x + u') * (x - u') := by simp [c]; ring
    rw [this]
    exact (p₁ ^ 2).mul_mem_left _ hx_sub_u'
  have hc_in_p₁ : c ∈ p₁ := by
    have : c = (u' ^ 2 - a_int) + (c - (u' ^ 2 - a_int)) := by ring
    rw [this]
    exact p₁.add_mem hu'_in (Ideal.pow_le_self (by omega) hc_sub)
  have hc_not_p₁_sq : c ∉ p₁ ^ 2 := by
    intro hmem
    have h1 : u' ^ 2 - a_int = c - (c - (u' ^ 2 - a_int)) := by ring
    exact hu'_not_sq (by rw [h1]; exact (p₁ ^ 2).sub_mem hmem hc_sub)
  have hc_not_p₂ : c ∉ p₂ := by
    intro hmem
    have hx_p₂ : x ∈ p₂ :=
      p₂.add_mem (p₂.mul_mem_right u' he₂) (p₂.mul_mem_right _ (by rw [pow_two]; exact p₂.mul_mem_left _ hp_in_p₂))
    have h1 : a_int = x * x - c := by simp [c, pow_two]
    exact ha_not_p₂ (by rw [h1]; exact p₂.sub_mem (p₂.mul_mem_left x hx_p₂) hmem)
  -- Step 8: Apply hform_int to c and derive valuation parity contradiction!
  obtain ⟨r, k, hrk⟩ := hform_int x (by simpa [c] using hc_pos)
  have hc_coe : (c : K) = (x : K) ^ 2 - (a_int : K) := by simp [c]
  have hc_ne : c ≠ 0 := fun h0 => hc_not_p₂ (h0 ▸ p₂.zero_mem)
  have hr_ne : r ≠ 0 := by
    intro h0
    have hcK : (c : K) = 0 := by rw [hc_coe, hrk, h0]; simp
    exact hc_ne (Subtype.ext hcK)
  have hk_ne : k ≠ 0 := by
    intro h0
    have hcK : (c : K) = 0 := by rw [hc_coe, hrk, h0]; simp
    exact hc_ne (Subtype.ext hcK)
  obtain ⟨mk, hmk_int⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) k (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) k))
  have hmk_ne_z : (mk : ℤ) ≠ 0 := nonZeroDivisors.ne_zero mk.2
  have hmk_ne_K : ((mk : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hmk_ne_z
  have hmk_int' : IsIntegral ℤ (((mk : ℤ) : K) * k) := by
    rwa [Submonoid.smul_def, zsmul_eq_mul] at hmk_int
  set β : 𝓞 K := ⟨((mk : ℤ) : K) * k, hmk_int'⟩
  have hβ_ne : β ≠ 0 := by
    intro h0
    have h1 : ((mk : ℤ) : K) * k = 0 := congrArg Subtype.val h0
    exact hk_ne (mul_left_cancel₀ hmk_ne_K (by simpa using h1))
  have hOK_eq : ((r.den : ℤ) : 𝓞 K) * ((mk : ℤ) : 𝓞 K) ^ 2 * c = ((r.num : ℤ) : 𝓞 K) * β ^ 2 := by
    apply Subtype.ext
    have hr_eq : (r : K) = ((r.num : ℤ) : K) / ((r.den : ℤ) : K) := by
      rw [Rat.cast_def]; simp
    have hden_ne : ((r.den : ℤ) : K) ≠ 0 := by exact_mod_cast r.pos.ne'
    have h1 : ((r.den : ℤ) : K) * (c : K) = ((r.num : ℤ) : K) * k ^ 2 := by
      rw [hc_coe, hrk, hr_eq]; field_simp [hden_ne]
    change ((r.den : ℤ) : K) * ((mk : ℤ) : K) ^ 2 * (c : K) =
      ((r.num : ℤ) : K) * (((mk : ℤ) : K) * k) ^ 2
    calc ((r.den : ℤ) : K) * ((mk : ℤ) : K) ^ 2 * (c : K)
        = ((mk : ℤ) : K) ^ 2 * (((r.den : ℤ) : K) * (c : K)) := by ring
      _ = ((mk : ℤ) : K) ^ 2 * (((r.num : ℤ) : K) * k ^ 2) := by rw [h1]
      _ = ((r.num : ℤ) : K) * (((mk : ℤ) : K) * k) ^ 2 := by ring
  have hspan_eq : Ideal.span {((r.den : ℤ) : 𝓞 K)} * Ideal.span {((mk : ℤ) : 𝓞 K)} ^ 2 * Ideal.span {c} =
      Ideal.span {((r.num : ℤ) : 𝓞 K)} * Ideal.span {β} ^ 2 := by
    simp only [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, hOK_eq]
  have hden_ne_0 : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hnum_ne_0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne
  have hmk_ne_0 : ((mk : ℤ) : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hmk_ne_z
  have hI_den : Ideal.span {((r.den : ℤ) : 𝓞 K)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hden_ne_0)
  have hI_mk : Ideal.span {((mk : ℤ) : 𝓞 K)} ^ 2 ≠ ⊥ := by
    rw [Ideal.span_singleton_pow]; exact mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hmk_ne_0)
  have hI_c : Ideal.span {c} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hc_ne
  have hI_num : Ideal.span {((r.num : ℤ) : 𝓞 K)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hnum_ne_0)
  have hI_β : Ideal.span {β} ^ 2 ≠ ⊥ := by
    rw [Ideal.span_singleton_pow]; exact mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hβ_ne)
  -- Count p₁ and p₂ on both sides
  have hcnt := fun (P : Ideal (𝓞 K)) =>
    congrArg (fun I => Multiset.count P (normalizedFactors I)) hspan_eq
  have hcnt_lhs : ∀ P : Ideal (𝓞 K),
      Multiset.count P (normalizedFactors (Ideal.span {((r.den : ℤ) : 𝓞 K)} * Ideal.span {((mk : ℤ) : 𝓞 K)} ^ 2 * Ideal.span {c})) =
      Multiset.count P (normalizedFactors (Ideal.span {((r.den : ℤ) : 𝓞 K)})) +
      2 * Multiset.count P (normalizedFactors (Ideal.span {((mk : ℤ) : 𝓞 K)})) +
      Multiset.count P (normalizedFactors (Ideal.span {c})) := by
    intro P
    rw [normalizedFactors_mul (mul_ne_zero hI_den hI_mk) hI_c,
      normalizedFactors_mul hI_den hI_mk, normalizedFactors_pow,
      Multiset.count_add, Multiset.count_add, Multiset.count_nsmul]
  have hcnt_rhs : ∀ P : Ideal (𝓞 K),
      Multiset.count P (normalizedFactors (Ideal.span {((r.num : ℤ) : 𝓞 K)} * Ideal.span {β} ^ 2)) =
      Multiset.count P (normalizedFactors (Ideal.span {((r.num : ℤ) : 𝓞 K)})) +
      2 * Multiset.count P (normalizedFactors (Ideal.span {β})) := by
    intro P
    rw [normalizedFactors_mul hI_num hI_β, normalizedFactors_pow,
      Multiset.count_add, Multiset.count_nsmul]
  have hp₁_eq := hcnt p₁
  rw [hcnt_lhs p₁, hcnt_rhs p₁,
    count_span_int_eq_factorization (p := p) p₁ hp₁_e (r.den : ℤ) hden_ne_0,
    count_span_int_eq_factorization (p := p) p₁ hp₁_e r.num hnum_ne_0] at hp₁_eq
  have hp₂_eq := hcnt p₂
  rw [hcnt_lhs p₂, hcnt_rhs p₂,
    count_span_int_eq_factorization (p := p) p₂ hp₂_e (r.den : ℤ) hden_ne_0,
    count_span_int_eq_factorization (p := p) p₂ hp₂_e r.num hnum_ne_0] at hp₂_eq
  -- Compute count p₁ (span {c}) = 1 and count p₂ (span {c}) = 0
  have hp₁_prime : Prime p₁ := Ideal.prime_of_isPrime hp₁_ne_bot (Ideal.IsMaximal.isPrime' p₁)
  have hc_cnt1 : Multiset.count p₁ (normalizedFactors (Ideal.span {c})) = 1 := by
    have hge1 : 1 ≤ Multiset.count p₁ (normalizedFactors (Ideal.span {c})) := by
      have hdvd : p₁ ∣ Ideal.span {c} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc_in_p₁))
      obtain ⟨Q, hQ_mem, hQP⟩ := exists_mem_normalizedFactors_of_dvd hI_c hp₁_prime.irreducible hdvd
      have hQ_eq : Q = p₁ := (associated_iff_eq.mp hQP).symm
      exact Multiset.one_le_count_iff_mem.mpr (hQ_eq ▸ hQ_mem)
    have hlt2 : Multiset.count p₁ (normalizedFactors (Ideal.span {c})) < 2 := by
      by_contra hge2
      push Not at hge2
      have hpow_dvd : p₁ ^ 2 ∣ Ideal.span {c} := by
        have h1 : p₁ ^ Multiset.count p₁ (normalizedFactors (Ideal.span {c})) ∣ Ideal.span {c} :=
          dvd_trans (pow_dvd_pow p₁ (le_refl _))
            (by
              have hprod := prod_normalizedFactors hI_c
              have hsub : Multiset.replicate (Multiset.count p₁ (normalizedFactors (Ideal.span {c}))) p₁ ≤
                  normalizedFactors (Ideal.span {c}) := Multiset.le_count_iff_replicate_le.mp le_rfl
              obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hsub
              have := congrArg Multiset.prod hs
              rw [Multiset.prod_add, Multiset.prod_replicate] at this
              exact dvd_trans ⟨s.prod, this⟩ (Associated.dvd hprod))
        exact dvd_trans (pow_dvd_pow p₁ hge2) h1
      exact hc_not_p₁_sq (Ideal.le_of_dvd hpow_dvd (Ideal.subset_span rfl))
    omega
  have hc_cnt2 : Multiset.count p₂ (normalizedFactors (Ideal.span {c})) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    exact hc_not_p₂ (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem) (Ideal.subset_span rfl))
  rw [hc_cnt1] at hp₁_eq
  rw [hc_cnt2] at hp₂_eq
  omega

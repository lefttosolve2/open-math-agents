import OMAStatements.S_mo_474481
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.NormNum

open NumberField
open OMA.S_mo_474481

private def twoIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

private instance : twoIdeal.IsMaximal :=
  @Int.ideal_span_isMaximal_of_prime 2 ⟨Nat.prime_two⟩

private theorem twoIdeal_ne_bot : twoIdeal ≠ ⊥ := by
  intro h
  exact (by norm_num : (2 : ℤ) ≠ 0) (Ideal.span_singleton_eq_bot.mp h)

private theorem map_twoIdeal (R : Type*) [CommRing R] :
    twoIdeal.map (algebraMap ℤ R) = Ideal.span {(2 : R)} := by
  simp [twoIdeal, Ideal.map_span]

private theorem liesOver_two_iff {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    P.LiesOver twoIdeal ↔ (2 : R) ∈ P := by
  rw [Ideal.liesOver_iff]
  have h : twoIdeal ≤ P.under ℤ ↔ (2 : R) ∈ P := by
    rw [← Ideal.map_le_iff_le_comap, map_twoIdeal, Ideal.span_singleton_le_iff_mem]
  exact ⟨fun eq => h.mp eq.le, fun htwo =>
    (inferInstance : twoIdeal.IsMaximal).eq_of_le
      (inferInstance : (P.under ℤ).IsPrime).ne_top (h.mpr htwo)⟩

private theorem four_le_prime_iff {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    Ideal.span {(4 : R)} ≤ P ↔ (2 : R) ∈ P := by
  rw [Ideal.span_singleton_le_iff_mem, show (4 : R) = 2 * 2 by norm_num]
  exact ⟨fun h => ((inferInstance : P.IsPrime).mem_or_mem h).elim id id,
    fun h => P.mul_mem_left 2 h⟩

private theorem reduceFour_surjective (R : Type*) [CommRing R] :
    Function.Surjective (reduceFour R) :=
  Ideal.Quotient.mk_surjective

private theorem reduceFour_ker (R : Type*) [CommRing R] :
    RingHom.ker (reduceFour R) = Ideal.span {(4 : R)} :=
  Ideal.mk_ker

private noncomputable def primesModFourEquiv (R : Type*) [CommRing R] :
    PrimeSpectrum (ModFour R) ≃ twoIdeal.primesOver R :=
  (Ideal.primeSpectrumQuotientOrderIsoZeroLocus (Ideal.span {(4 : R)})).toEquiv.trans
    { toFun := fun P =>
        ⟨P.val.asIdeal, P.val.isPrime, (liesOver_two_iff P.val.asIdeal).mpr
          ((four_le_prime_iff P.val.asIdeal).mp P.property)⟩
      invFun := fun P =>
        ⟨⟨P.val, inferInstance⟩, (four_le_prime_iff P.val).mpr
          ((liesOver_two_iff P.val).mp inferInstance)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem two_mem_pow_iff {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver twoIdeal] (k : ℕ) :
    (2 : 𝓞 K) ∈ P ^ k ↔ k ≤ P.ramificationIdx ℤ := by
  have hI : twoIdeal.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot twoIdeal_ne_bot
  have hP : P ≠ ⊥ := by
    have htwo := (liesOver_two_iff P).mp inferInstance
    intro h
    rw [h, Ideal.mem_bot] at htwo
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) htwo
  have hfinite :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP inferInstance) hI
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity twoIdeal P hI,
    ← hfinite.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le, map_twoIdeal,
    Ideal.span_singleton_le_iff_mem]

private theorem quotient_two_mem_pow_iff {K : Type*} [Field K] [NumberField K]
    (Q : PrimeSpectrum (ModFour (𝓞 K))) (k : ℕ) :
    (2 : ModFour (𝓞 K)) ∈ Q.asIdeal ^ k ↔
      k ≤ ((primesModFourEquiv (𝓞 K)) Q).val.ramificationIdx ℤ := by
  let R := 𝓞 K
  let f := reduceFour R
  let P := (primesModFourEquiv R Q).val
  let e := P.ramificationIdx ℤ
  have hmap : (P ^ k).map f = Q.asIdeal ^ k := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ k) (Ideal.map_comap_of_surjective f (reduceFour_surjective R) Q.asIdeal)
  -- Multiplying one further time by two puts the quotient kernel in the next power.
  have hfour : Ideal.span {(4 : R)} ≤ P ^ (e + 1) := by
    rw [Ideal.span_singleton_le_iff_mem, pow_succ, show (4 : R) = 2 * 2 by norm_num]
    exact Ideal.mul_mem_mul ((two_mem_pow_iff P e).mpr le_rfl)
      ((liesOver_two_iff P).mp inferInstance)
  change (2 : ModFour R) ∈ Q.asIdeal ^ k ↔ k ≤ e
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hk
    have htwo : (2 : R) ∈ P ^ k ⊔ Ideal.span {(4 : R)} := by
      rw [← reduceFour_ker R, RingHom.ker_eq_comap_bot,
        ← Ideal.comap_map_of_surjective f (reduceFour_surjective R), hmap, Ideal.mem_comap]
      simpa only [map_ofNat] using h
    have hle : P ^ k ⊔ Ideal.span {(4 : R)} ≤ P ^ (e + 1) :=
      sup_le (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hk)) hfour
    exact (Nat.not_succ_le_self e) ((two_mem_pow_iff P (e + 1)).mp (hle htwo))
  · intro hk
    rw [← hmap, ← map_ofNat f 2]
    exact Ideal.mem_map_of_mem f ((two_mem_pow_iff P k).mpr hk)

private theorem prime_exponent_le_four {K : Type*} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 4) (P : twoIdeal.primesOver (𝓞 K)) :
    P.val.ramificationIdx ℤ ≤ 4 := by
  classical
  have hsum := Ideal.sum_ramification_inertia_eq_finrank twoIdeal (𝓞 K)
  rw [RingOfIntegers.rank, hdegree] at hsum
  have hterm : P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun p _ => Nat.zero_le
      (p.val.ramificationIdx ℤ * p.val.inertiaDeg ℤ)) (Finset.mem_univ P)
  exact (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P.val ℤ)).trans hterm

private theorem exponent_eq_ramificationIdx {K : Type*} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 4) (Q : PrimeSpectrum (ModFour (𝓞 K))) :
    exponent Q.asIdeal = (primesModFourEquiv (𝓞 K) Q).val.ramificationIdx ℤ := by
  classical
  let P := primesModFourEquiv (𝓞 K) Q
  let e := P.val.ramificationIdx ℤ
  have he : e ≤ 4 := prime_exponent_le_four hdegree P
  have hfilter : ((Finset.Icc 1 4).filter fun k : ℕ => (2 : ModFour (𝓞 K)) ∈ Q.asIdeal ^ k) =
      Finset.Icc 1 e := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, quotient_two_mem_pow_iff]
    change (1 ≤ k ∧ k ≤ 4) ∧ k ≤ e ↔ 1 ≤ k ∧ k ≤ e
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans he⟩, h.2⟩⟩
  change exponent Q.asIdeal = e
  simp only [exponent, hfilter, Nat.card_Icc, Nat.add_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_474481.main := by
  intro K _ _ n m u v hn hm hu hv hgen hdegree
  classical
  let R := 𝓞 K
  refine ⟨?_, PrimeSpectrum.comap_injective_of_surjective _ (reduceFour_surjective R), ?_, ?_⟩
  · change (Ideal.span {(4 : R)}).absNorm = 256
    rw [show (4 : R) = ((4 : ℕ) : R) by norm_num, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, hdegree]
    norm_num
  · intro Q
    rw [exponent_eq_ramificationIdx hdegree]
    exact Ideal.ramificationIdx_pos _ ℤ
  · change Ideal.span {(2 : R)} = ∏ᶠ Q : PrimeSpectrum (ModFour R),
      (Q.asIdeal.comap (reduceFour R)) ^ exponent Q.asIdeal
    rw [← map_twoIdeal, Ideal.map_algebraMap_eq_finsetProd_pow twoIdeal_ne_bot,
      ← Finset.prod_set_coe, ← finprod_eq_prod_of_fintype,
      ← finprod_comp_equiv (primesModFourEquiv R)]
    simp only [exponent_eq_ramificationIdx hdegree]
    rfl

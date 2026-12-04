import OMAStatements.S_mo_97708

namespace OMA.P_mo_97708

open OMA.S_mo_97708

lemma associated_ideal_eq {R : Type*} [CommRing R] {I J : Ideal R} (h : Associated I J) :
    I = J := by
  obtain ⟨u, hu⟩ := h
  have hu1 : (u : Ideal R) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
  rw [← hu]
  simp [hu1]

lemma count_le_iff_le_pow {C : Type*} [CommRing C] [IsDedekindDomain C]
    (v : IsDedekindDomain.HeightOneSpectrum C) {I : Ideal C} (hI : I ≠ ⊥) {k : ℕ} :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk I).factors ↔ I ≤ v.asIdeal ^ k := by
  have hI0 : Associates.mk I ≠ 0 := fun h0 => hI (Associates.mk_eq_zero.mp h0)
  rw [← Associates.prime_pow_dvd_iff_le hI0 v.associates_irreducible]
  rw [← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

lemma count_le_of_le {C : Type*} [CommRing C] [IsDedekindDomain C]
    (v : IsDedekindDomain.HeightOneSpectrum C) {I J : Ideal C} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIJ : I ≤ J) :
    (Associates.mk v.asIdeal).count (Associates.mk J).factors ≤
      (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  rw [count_le_iff_le_pow v hI]
  exact hIJ.trans ((count_le_iff_le_pow v hJ).mp le_rfl)

lemma count_eq_zero_of_not_le {C : Type*} [CommRing C] [IsDedekindDomain C]
    (v : IsDedekindDomain.HeightOneSpectrum C) {I : Ideal C} (hI : I ≠ ⊥)
    (hnot : ¬ I ≤ v.asIdeal) :
    (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
  by_contra h0
  have h1 : 1 ≤ (Associates.mk v.asIdeal).count (Associates.mk I).factors := Nat.pos_of_ne_zero h0
  rw [count_le_iff_le_pow v hI, pow_one] at h1
  exact hnot h1

lemma count_mul_ideal {C : Type*} [CommRing C] [IsDedekindDomain C]
    (v : IsDedekindDomain.HeightOneSpectrum C) {I J : Ideal C} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    (Associates.mk v.asIdeal).count (Associates.mk (I * J)).factors =
      (Associates.mk v.asIdeal).count (Associates.mk I).factors +
        (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
  have hI0 : Associates.mk I ≠ 0 := fun h => hI (Associates.mk_eq_zero.mp h)
  have hJ0 : Associates.mk J ≠ 0 := fun h => hJ (Associates.mk_eq_zero.mp h)
  rw [← Associates.mk_mul_mk, Associates.count_mul hI0 hJ0 v.associates_irreducible]

lemma count_finset_prod_ideal {C ι : Type*} [CommRing C] [IsDedekindDomain C]
    (v : IsDedekindDomain.HeightOneSpectrum C) (s : Finset ι) (f : ι → Ideal C)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (Associates.mk v.asIdeal).count (Associates.mk (∏ i ∈ s, f i)).factors =
      ∑ i ∈ s, (Associates.mk v.asIdeal).count (Associates.mk (f i)).factors := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [Associates.mk_one, Associates.factors_one]
    exact Associates.count_zero v.associates_irreducible
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot]
      exact (Finset.prod_ne_zero_iff).mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [count_mul_ideal v ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma ideal_eq_of_forall_count {C : Type*} [CommRing C] [IsDedekindDomain C]
    {I J : Ideal C} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcount : ∀ v : IsDedekindDomain.HeightOneSpectrum C,
      (Associates.mk v.asIdeal).count (Associates.mk I).factors =
        (Associates.mk v.asIdeal).count (Associates.mk J).factors) :
    I = J := by
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI,
      ← Ideal.finprod_heightOneSpectrum_factorization hJ]
  have hfun : (fun v : IsDedekindDomain.HeightOneSpectrum C => v.maxPowDividing I) =
      (fun v : IsDedekindDomain.HeightOneSpectrum C => v.maxPowDividing J) := by
    ext1 v
    simp only [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hcount v]
  rw [hfun]

lemma comap_ne_bot_of_isIntegral {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [NoZeroSMulDivisors A B] [Algebra.IsIntegral A B]
    {Q : Ideal B} (hQ : Q ≠ ⊥) : Ideal.comap (algebraMap A B) Q ≠ ⊥ := by
  obtain ⟨y, hyQ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hex : ∃ n : ℕ, ∃ p : Polynomial A, p ≠ 0 ∧ p.natDegree = n ∧ Polynomial.aeval y p = 0 := by
    obtain ⟨p, hp_monic, hpy⟩ := Algebra.IsIntegral.isIntegral (R := A) y
    exact ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hpy⟩
  classical
  let n := Nat.find hex
  obtain ⟨p, hp0, hdeg, hpy⟩ := Nat.find_spec hex
  have hp_c0 : p.coeff 0 ≠ 0 := by
    intro hc0
    have hX : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨q, hq⟩ := hX
    have hq0 : q ≠ 0 := fun hq_eq => hp0 (by simp [hq, hq_eq])
    have hqy : Polynomial.aeval y q = 0 := by
      have h1 : y * Polynomial.aeval y q = 0 := by
        simpa [hq, map_mul, Polynomial.aeval_X] using hpy
      exact (mul_eq_zero.mp h1).resolve_left hy0
    have hq_deg : q.natDegree < n := by
      change q.natDegree < Nat.find hex
      rw [← hdeg, hq, Polynomial.natDegree_X_mul hq0]
      omega
    exact Nat.find_min hex hq_deg ⟨q, hq0, rfl, hqy⟩
  have hX : Polynomial.X ∣ p - Polynomial.C (p.coeff 0) := by
    rw [Polynomial.X_dvd_iff]
    simp
  obtain ⟨r, hr⟩ := hX
  have hc0_mem : algebraMap A B (p.coeff 0) ∈ Q := by
    have h1 : Polynomial.aeval y (p - Polynomial.C (p.coeff 0)) = y * Polynomial.aeval y r := by
      rw [hr, map_mul, Polynomial.aeval_X]
    rw [map_sub, hpy, Polynomial.aeval_C, zero_sub] at h1
    have h2 : algebraMap A B (p.coeff 0) = -(y * Polynomial.aeval y r) := by
      rw [← neg_neg (algebraMap A B (p.coeff 0)), h1]
    rw [h2]
    exact Q.neg_mem (Q.mul_mem_right _ hyQ)
  intro hbot
  have hzero : p.coeff 0 = 0 := by
    rw [← Ideal.mem_bot, ← hbot, Ideal.mem_comap]
    exact hc0_mem
  exact hp_c0 hzero

lemma exists_mem_not_mem_sq {B : Type*} [CommRing B] [IsDedekindDomain B]
    {q : Ideal B} (hq_prime : q.IsPrime) (hq_ne : q ≠ ⊥) :
    ∃ π ∈ q, π ∉ q ^ 2 := by
  have hne : q ^ 2 ≠ q := by
    intro heq
    have hq0 : Associates.mk q ≠ 0 := fun h => hq_ne (Associates.mk_eq_zero.mp h)
    have hmul : Associates.mk q * Associates.mk q = Associates.mk q * 1 := by
      rw [mul_one, Associates.mk_mul_mk, ← sq, heq]
    have h1 : Associates.mk q = 1 := mul_left_cancel₀ hq0 hmul
    have hu : IsUnit q := Associates.mk_eq_one.mp h1
    exact hq_prime.ne_top (Ideal.isUnit_iff.mp hu)
  have hlt : q ^ 2 < q := lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) hne
  exact SetLike.exists_of_lt hlt

lemma pow_two_dvd_add_pow {B : Type*} [CommRing B] (a π : B) (n : ℕ) :
    π ^ 2 ∣ (a + π) ^ (n + 1) - (a ^ (n + 1) + π * (↑(n + 1) * a ^ n)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_one, pow_zero, mul_one, sub_self, dvd_zero]
  | succ n ihn =>
    have hstep : (a + π) ^ (n + 1 + 1) -
        (a ^ (n + 1 + 1) + π * ((↑(n + 1 + 1) : B) * a ^ (n + 1))) =
        ((a + π) ^ (n + 1) - (a ^ (n + 1) + π * ((↑(n + 1) : B) * a ^ n))) * (a + π) +
        π ^ 2 * ((↑(n + 1) : B) * a ^ n) := by
      push_cast
      ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_left ihn _) ⟨(↑(n + 1) : B) * a ^ n, rfl⟩

lemma pow_two_dvd_eval_add_sub {B : Type*} [CommRing B] (p : Polynomial B) (a π : B) :
    π ^ 2 ∣ p.eval (a + π) - (p.eval a + π * p.derivative.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    have hrew : (p.eval (a + π) + q.eval (a + π)) -
        ((p.eval a + q.eval a) + π * (p.derivative.eval a + q.derivative.eval a)) =
        (p.eval (a + π) - (p.eval a + π * p.derivative.eval a)) +
        (q.eval (a + π) - (q.eval a + π * q.derivative.eval a)) := by ring
    rw [hrew]
    exact dvd_add hp hq
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_C_mul_X_pow]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one]
      have hfactor : c * (a + π) ^ (n + 1) - (c * a ^ (n + 1) + π * (c * ↑(n + 1) * a ^ n)) =
          c * ((a + π) ^ (n + 1) - (a ^ (n + 1) + π * (↑(n + 1) * a ^ n))) := by ring
      rw [hfactor]
      exact dvd_mul_of_dvd_right (pow_two_dvd_add_pow a π n) c

lemma exists_integral_primitive_element (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] :
    ∃ α : NumberField.RingOfIntegers L, IntermediateField.adjoin K {(α : L)} = ⊤ := by
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral ℚ α₀ := Algebra.IsIntegral.isIntegral α₀
  let q := minpoly ℚ α₀
  have hq_monic : q.Monic := minpoly.monic hint
  let d := q.natDegree
  let D : ℕ := ∏ i ∈ Finset.range d, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q.coeff i).pos
  have hD_ne0 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD_pos.ne'
  let c_int : ℕ → ℤ := fun i =>
    (q.coeff i).num * (∏ j ∈ (Finset.range d).erase i, ((q.coeff j).den : ℤ))
  have hc_int : ∀ i ∈ Finset.range d, (c_int i : ℚ) = (D : ℚ) * q.coeff i := by
    intro i hi
    simp only [c_int, Int.cast_mul, Int.cast_prod, Int.cast_natCast, D]
    rw [Nat.cast_prod, ← Finset.mul_prod_erase (Finset.range d) (fun j => ((q.coeff j).den : ℚ)) hi]
    have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).pos.ne'
    have hmul_den : ((q.coeff i).num : ℚ) = q.coeff i * ((q.coeff i).den : ℚ) := by
      have hcast : ((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ) = q.coeff i := by
        rw [← Rat.cast_def]
        simp
      exact (div_eq_iff hden_ne).mp hcast
    rw [hmul_den]
    ring
  let P : Polynomial ℤ := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.C ((D : ℤ) ^ (d - i - 1) * c_int i) * Polynomial.X ^ i
  have hP_deg : (∑ i ∈ Finset.range d, Polynomial.C ((D : ℤ) ^ (d - i - 1) * c_int i) *
      Polynomial.X ^ i).degree < (d : WithBot ℕ) := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add hP_deg
  have hP_eval : Polynomial.aeval ((D : ℤ) • α₀) P = 0 := by
    have hsmul : (D : ℤ) • α₀ = ((D : ℕ) : L) * α₀ := by
      rw [zsmul_eq_mul]
      norm_cast
    have hq_eval : Polynomial.aeval α₀ q = 0 := minpoly.aeval ℚ α₀
    have hq_sum : α₀ ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ L (q.coeff i) * α₀ ^ i = 0 := by
      have hsplit : q = Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (q.coeff i) * Polynomial.X ^ i := by
        ext m
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
        by_cases hm : m < d
        · rw [if_neg (by omega), zero_add,
            Finset.sum_eq_single m
              (fun i _ him => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => him h.symm)])
              (fun hmn => False.elim (hmn (Finset.mem_range.mpr hm))),
            Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · by_cases hmeq : m = d
          · subst hmeq
            rw [if_pos rfl, Finset.sum_eq_zero (fun i hi => by
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (by rw [Finset.mem_range] at hi; omega)]),
              add_zero, hq_monic.coeff_natDegree]
          · have hgt : d < m := by omega
            rw [if_neg (Nat.ne_of_gt hgt), Finset.sum_eq_zero (fun i hi => by
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (by rw [Finset.mem_range] at hi; omega)]),
              add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have h1 := congrArg (Polynomial.aeval α₀) hsplit
      rw [hq_eval] at h1
      simpa [map_add, map_sum, map_mul, map_pow] using h1.symm
    have hmul := congrArg (fun z : L => ((D : ℕ) : L) ^ d * z) hq_sum
    simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
    rw [hsmul]
    simp only [P, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    convert hmul using 2
    · rw [← mul_pow]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hrat := hc_int i hi
      have hratL := congrArg (algebraMap ℚ L) hrat
      simp only [map_mul, map_intCast, map_natCast] at hratL
      simp only [map_natCast]
      rw [eq_intCast, hratL]
      have hd_eq : d = (d - i - 1) + 1 + i := by omega
      calc (((D : ℕ) : L) ^ (d - i - 1) * (((D : ℕ) : L) * algebraMap ℚ L (q.coeff i))) *
              (((D : ℕ) : L) * α₀) ^ i
          = ((D : ℕ) : L) ^ ((d - i - 1) + 1 + i) * (algebraMap ℚ L (q.coeff i) * α₀ ^ i) := by
            rw [mul_pow, pow_add, pow_add, pow_one]; ring
        _ = ((D : ℕ) : L) ^ d * (algebraMap ℚ L (q.coeff i) * α₀ ^ i) := by rw [← hd_eq]
  have hint_prod : IsIntegral ℤ ((D : ℤ) • α₀) := ⟨P, hP_monic, hP_eval⟩
  let α : NumberField.RingOfIntegers L := ⟨(D : ℤ) • α₀, hint_prod⟩
  refine ⟨α, ?_⟩
  have hm0 : (algebraMap ℤ K (D : ℤ)) ≠ 0 := by
    simpa using hD_ne0
  have hα_eq : (α : L) = algebraMap K L (algebraMap ℤ K (D : ℤ)) * α₀ := by
    change (D : ℤ) • α₀ = _
    rw [zsmul_eq_mul]
    congr 1
    simp
  rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_le_iff]
  intro y hy
  rcases Set.mem_singleton_iff.mp hy with hy_eq
  rw [hy_eq]
  have hmem : (α : L) ∈ IntermediateField.adjoin K {(α : L)} :=
    IntermediateField.mem_adjoin_simple_self K (α : L)
  have hinv : algebraMap K L (algebraMap ℤ K (D : ℤ))⁻¹ * (α : L) = α₀ := by
    rw [hα_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]
  rw [← hinv]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) hmem

noncomputable def sigmaB
    {K L E : Type} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ : E ≃ₐ[K] E) (x : NumberField.RingOfIntegers L) : NumberField.RingOfIntegers E :=
  ⟨σ (algebraMap L E (x : L)), by
    have hx : IsIntegral ℤ (x : L) := x.2
    have hxE : IsIntegral ℤ (algebraMap L E (x : L)) := hx.map (IsScalarTower.toAlgHom ℤ L E)
    exact hxE.map (σ.restrictScalars ℤ)⟩

lemma sigmaB_coe
    {K L E : Type} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ : E ≃ₐ[K] E) (x : NumberField.RingOfIntegers L) :
    ((sigmaB σ x : NumberField.RingOfIntegers E) : E) = σ (algebraMap L E (x : L)) := rfl

lemma sigmaB_mul
    {K L E : Type} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ : E ≃ₐ[K] E) (x y : NumberField.RingOfIntegers L) :
    sigmaB σ (x * y) = sigmaB σ x * sigmaB σ y := by
  apply Subtype.ext
  change σ (algebraMap L E ((x * y : NumberField.RingOfIntegers L) : L)) =
    ((sigmaB σ x * sigmaB σ y : NumberField.RingOfIntegers E) : E)
  push_cast
  simp [sigmaB_coe, map_mul]

lemma sigmaB_add
    {K L E : Type} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ : E ≃ₐ[K] E) (x y : NumberField.RingOfIntegers L) :
    sigmaB σ (x + y) = sigmaB σ x + sigmaB σ y := by
  apply Subtype.ext
  change σ (algebraMap L E ((x + y : NumberField.RingOfIntegers L) : L)) =
    ((sigmaB σ x + sigmaB σ y : NumberField.RingOfIntegers E) : E)
  push_cast
  simp [sigmaB_coe, map_add]

lemma sigmaB_algebraMap
    {K L E : Type} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ : E ≃ₐ[K] E) (a : NumberField.RingOfIntegers K) :
    sigmaB σ (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) a) =
      algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers E) a := by
  apply Subtype.ext
  change σ (algebraMap L E ((algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) a :
      NumberField.RingOfIntegers L) : L)) =
    ((algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers E) a :
      NumberField.RingOfIntegers E) : E)
  have h1 : ((algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) a :
      NumberField.RingOfIntegers L) : L) = algebraMap K L (a : K) := by
    change algebraMap (NumberField.RingOfIntegers L) L _ = _
    rw [← IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) L,
      IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K) K L]
  have h2 : ((algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers E) a :
      NumberField.RingOfIntegers E) : E) = algebraMap K E (a : K) := by
    change algebraMap (NumberField.RingOfIntegers E) E _ = _
    rw [← IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers E) E,
      IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K) K E]
  rw [h1, h2, ← IsScalarTower.algebraMap_apply K L E, σ.commutes]

lemma sigmaB_aeval
    {K L E : Type} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ : E ≃ₐ[K] E) (P : Polynomial (NumberField.RingOfIntegers K))
    (x : NumberField.RingOfIntegers L) :
    sigmaB σ (Polynomial.aeval x P) =
      Polynomial.eval (sigmaB σ x) (P.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers E))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, sigmaB_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
      sigmaB_mul, sigmaB_algebraMap]
    congr 1
    apply Subtype.ext
    change σ (algebraMap L E ((x ^ n : NumberField.RingOfIntegers L) : L)) =
      ((sigmaB σ x ^ n : NumberField.RingOfIntegers E) : E)
    push_cast
    simp [sigmaB_coe, map_pow]

lemma adjoin_eq_top_of_not_fixed
    (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [IsGalois K E]
    (S : Finset (E ≃ₐ[K] E))
    (hS_rep : ∀ q : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E, q ≠ QuotientGroup.mk 1 →
      ∃! σ, σ ∈ S ∧ (σ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) = q)
    (x : L)
    (hnot : ∀ σ ∈ S, σ (algebraMap L E x) ≠ algebraMap L E x) :
    IntermediateField.adjoin K {x} = ⊤ := by
  by_contra hne
  let ι : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  let M : IntermediateField K E := IntermediateField.map ι (IntermediateField.adjoin K {x})
  let L_img : IntermediateField K E := AlgHom.fieldRange ι
  have hlt : M < L_img := by
    refine lt_of_le_of_ne ?_ ?_
    · intro y hy
      rcases hy with ⟨z, _, rfl⟩
      exact ⟨z, rfl⟩
    · intro heq
      apply hne
      rw [eq_top_iff]
      intro z _
      have hz : ι z ∈ M := by
        rw [heq]
        exact ⟨z, rfl⟩
      rcases hz with ⟨w, hw, hweq⟩
      have hzw : w = z := ι.injective hweq
      rwa [← hzw]
  have hfix : L_img.fixingSubgroup < M.fixingSubgroup :=
    (IsGalois.intermediateFieldEquivSubgroup (F := K) (E := E)).lt_iff_lt.mpr hlt
  obtain ⟨τ, hτM, hτH⟩ := SetLike.exists_of_lt hfix
  have hτH' : τ ∉ intermediateSubgroup K L E := hτH
  have hq : (τ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) ≠ QuotientGroup.mk 1 := by
    intro heq
    apply hτH'
    rw [QuotientGroup.eq, mul_one, inv_mem_iff] at heq
    exact heq
  obtain ⟨σ, ⟨hσS, hσq⟩, _⟩ := hS_rep _ hq
  have hdiff : τ⁻¹ * σ ∈ intermediateSubgroup K L E := by
    rw [← QuotientGroup.eq]
    exact hσq.symm
  have hfix_x : σ (algebraMap L E x) = algebraMap L E x := by
    have h1 : (τ⁻¹ * σ) (algebraMap L E x) = algebraMap L E x :=
      hdiff ⟨algebraMap L E x, x, rfl⟩
    have h2 : τ (algebraMap L E x) = algebraMap L E x :=
      hτM ⟨algebraMap L E x, x, IntermediateField.mem_adjoin_simple_self K x, rfl⟩
    calc σ (algebraMap L E x)
        = τ ((τ⁻¹ * σ) (algebraMap L E x)) := by simp [AlgEquiv.mul_apply]
      _ = τ (algebraMap L E x) := by rw [h1]
      _ = algebraMap L E x := h2
  exact hnot σ hσS hfix_x

lemma noZeroSMulDivisors_ringOfIntegers (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] :
    NoZeroSMulDivisors (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) := by
  rw [noZeroSMulDivisors_iff]
  intro a b hab
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  have hmul : algebraMap A B a * b = 0 := by rwa [← Algebra.smul_def]
  rcases mul_eq_zero.mp hmul with ha | hb
  · left
    apply Subtype.ext
    have haL : algebraMap K L (a : K) = 0 := by
      have hAK : (a : K) = algebraMap A K a := rfl
      rw [hAK, ← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, ha, map_zero]
    have haK : (a : K) = 0 := (map_eq_zero_iff _ (RingHom.injective (algebraMap K L))).mp haL
    have hzero : (a : K) = ((0 : A) : K) := haK
    exact hzero
  · exact Or.inr hb

lemma fixing_of_adjoin_top
    (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (x : L) (hx_top : IntermediateField.adjoin K {x} = ⊤)
    (τ : E ≃ₐ[K] E) (hτx : τ (algebraMap L E x) = algebraMap L E x) :
    τ ∈ intermediateSubgroup K L E := by
  intro y
  rcases y.2 with ⟨z, hz⟩
  rw [← hz]
  clear hz
  change τ (algebraMap L E z) = algebraMap L E z
  have halg_top : Algebra.adjoin K {x} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun u hu => by
        rw [Set.mem_singleton_iff.mp hu]
        exact (Algebra.IsIntegral.isIntegral x).isAlgebraic),
      hx_top]
    rfl
  have hz_alg : z ∈ Algebra.adjoin K {x} := by rw [halg_top]; trivial
  induction hz_alg using Algebra.adjoin_induction with
  | mem u hu => rw [Set.mem_singleton_iff.mp hu]; exact hτx
  | algebraMap r => rw [← IsScalarTower.algebraMap_apply K L E, τ.commutes]
  | add u v _ _ ihu ihv => simp only [map_add, ihu, ihv]
  | mul u v _ _ ihu ihv => simp only [map_mul, ihu, ihv]

lemma exists_local_gen
    (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [IsGalois K E]
    (S : Finset (E ≃ₐ[K] E))
    (hS_not_mem : ∀ σ ∈ S, σ ∉ intermediateSubgroup K L E)
    (hS_rep : ∀ q : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E, q ≠ QuotientGroup.mk 1 →
      ∃! σ, σ ∈ S ∧ (σ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) = q)
    (𝔮 : Ideal (NumberField.RingOfIntegers L))
    (h𝔮_prime : 𝔮.IsPrime) (h𝔮_ne : 𝔮 ≠ ⊥) :
    ∃ (x : NumberField.RingOfIntegers L) (h : Polynomial (NumberField.RingOfIntegers K)),
      h.Monic ∧
      h.eval 0 ∉ Ideal.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) 𝔮 ∧
      Polynomial.aeval x (h.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ∈ 𝔮 ∧
      Polynomial.aeval x (h.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ∉ 𝔮 ^ 2 ∧
      Polynomial.aeval x (h.derivative.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ∉ 𝔮 ∧
      (∀ b : NumberField.RingOfIntegers L, ∃ r ∈ Algebra.adjoin (NumberField.RingOfIntegers K) ({x} : Set (NumberField.RingOfIntegers L)), b - r ∈ 𝔮) ∧
      (∀ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) 𝔮) (NumberField.RingOfIntegers L),
        Q ≠ 𝔮 → x ∈ Q) ∧
      (∀ σ ∈ S, σ (algebraMap L E (x : L)) ≠ algebraMap L E (x : L)) ∧
      IntermediateField.adjoin K {(x : L)} = ⊤ := by
  classical
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  let 𝔭 := Ideal.comap (algebraMap A B) 𝔮
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  have : Algebra.IsIntegral A B := inferInstance
  have : NoZeroSMulDivisors A B := noZeroSMulDivisors_ringOfIntegers K L
  have h𝔭_ne : 𝔭 ≠ ⊥ := comap_ne_bot_of_isIntegral h𝔮_ne
  have h𝔭_prime : 𝔭.IsPrime := h𝔮_prime.comap _
  have h𝔭_max : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal h𝔭_prime h𝔭_ne
  have h𝔮_max : 𝔮.IsMaximal := Ideal.IsPrime.isMaximal h𝔮_prime h𝔮_ne
  have : Finite (A ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 h𝔭_ne
  have : Finite (B ⧸ 𝔮) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮 h𝔮_ne
  let : Field (A ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let : Field (B ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  let qmap : (A ⧸ 𝔭) →+* (B ⧸ 𝔮) := Ideal.quotientMap 𝔮 (algebraMap A B) le_rfl
  let : Algebra (A ⧸ 𝔭) (B ⧸ 𝔮) := RingHom.toAlgebra qmap
  have : FiniteDimensional (A ⧸ 𝔭) (B ⧸ 𝔮) := Module.Finite.of_finite
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element (A ⧸ 𝔭) (B ⧸ 𝔮)
  have hθ₁ : ∃ θ₁ : B ⧸ 𝔮, θ₁ ≠ 0 ∧ IntermediateField.adjoin (A ⧸ 𝔭) {θ₁} = ⊤ := by
    by_cases h0 : θ₀ = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [h0] at hθ₀
      have hbot : IntermediateField.adjoin (A ⧸ 𝔭) {(0 : B ⧸ 𝔮)} = ⊥ := by
        rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact zero_mem _
      rw [hbot] at hθ₀
      rw [eq_top_iff, ← hθ₀]
      exact bot_le
    · exact ⟨θ₀, h0, hθ₀⟩
  obtain ⟨θ₁, hθ₁_ne0, hθ₁_top⟩ := hθ₁
  let h_bar : Polynomial (A ⧸ 𝔭) := minpoly (A ⧸ 𝔭) θ₁
  have h_bar_int : IsIntegral (A ⧸ 𝔭) θ₁ := Algebra.IsIntegral.isIntegral θ₁
  have h_bar_monic : h_bar.Monic := minpoly.monic h_bar_int
  have h_bar_irr : Irreducible h_bar := minpoly.irreducible h_bar_int
  have h_bar_sep : h_bar.Separable := Algebra.IsSeparable.isSeparable (A ⧸ 𝔭) θ₁
  have h_bar_deg : 0 < h_bar.natDegree := minpoly.natDegree_pos h_bar_int
  have h_bar_eval0 : h_bar.eval 0 ≠ 0 := by
    intro hev
    have hc0 : h_bar.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hev]
    have hX : Polynomial.X ∣ h_bar := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨q, hq⟩ := hX
    rcases h_bar_irr.isUnit_or_isUnit hq with huX | huq
    · have h0 : (Polynomial.X : Polynomial (A ⧸ 𝔭)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huX
      simp at h0
    · obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp huq
      have h1 : Polynomial.aeval θ₁ q * Polynomial.aeval θ₁ r = 1 := by
        have := congrArg (Polynomial.aeval θ₁) hr
        simpa using this
      have h2 : θ₁ * Polynomial.aeval θ₁ q = 0 := by
        have hae : Polynomial.aeval θ₁ h_bar = 0 := minpoly.aeval (A ⧸ 𝔭) θ₁
        rw [hq, map_mul, Polynomial.aeval_X] at hae
        exact hae
      have hq0 : Polynomial.aeval θ₁ q = 0 := (mul_eq_zero.mp h2).resolve_left hθ₁_ne0
      rw [hq0, zero_mul] at h1
      exact zero_ne_one h1
  have h_bar_deriv_ne : Polynomial.aeval θ₁ h_bar.derivative ≠ 0 := by
    obtain ⟨a, b, hab⟩ := h_bar_sep
    have h1 : Polynomial.aeval θ₁ a * Polynomial.aeval θ₁ h_bar +
        Polynomial.aeval θ₁ b * Polynomial.aeval θ₁ h_bar.derivative = 1 := by
      simpa using congrArg (Polynomial.aeval θ₁) hab
    rw [minpoly.aeval, mul_zero, zero_add] at h1
    intro hz
    rw [hz, mul_zero] at h1
    exact zero_ne_one h1
  let d := h_bar.natDegree
  let coeffLift : ℕ → A := fun i =>
    if i < d then Classical.choose (Ideal.Quotient.mk_surjective (h_bar.coeff i)) else 0
  let h : Polynomial A :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (coeffLift i) * Polynomial.X ^ i
  have h_sum_deg : (∑ i ∈ Finset.range d, Polynomial.C (coeffLift i) * Polynomial.X ^ i).degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  have h_monic : h.Monic := Polynomial.monic_X_pow_add h_sum_deg
  have h_map_eq : h.map (Ideal.Quotient.mk 𝔭) = h_bar := by
    ext m
    rw [Polynomial.coeff_map]
    by_cases hmd : m < d
    · have hcoeff : h.coeff m = coeffLift m := by
        simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hmd),
          zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him; simp [him.symm]
        · intro hm_n; exact False.elim (hm_n (Finset.mem_range.mpr hmd))
      rw [hcoeff]
      simp only [coeffLift, if_pos hmd]
      exact Classical.choose_spec (Ideal.Quotient.mk_surjective (h_bar.coeff m))
    · by_cases hmeq : m = d
      · subst hmeq
        have hcoeff : h.coeff d = 1 := by
          simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          have hs : ∑ x ∈ Finset.range d, (if d = x then coeffLift x else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
          simp [hs]
        rw [hcoeff, map_one]
        exact h_bar_monic.coeff_natDegree.symm
      · have hgt : d < m := by omega
        have hcoeff : h.coeff m = 0 := by
          simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hgt),
            zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          exact Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
        rw [hcoeff, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
  have hh0_not_mem : h.eval 0 ∉ 𝔭 := by
    intro hmem
    apply h_bar_eval0
    have hev : Ideal.Quotient.mk 𝔭 (h.eval 0) = h_bar.eval 0 := by
      rw [← h_map_eq, Polynomial.eval_map, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    have h0 : Ideal.Quotient.mk 𝔭 (h.eval 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hev.symm.trans h0
  obtain ⟨θ₂, hθ₂⟩ := Ideal.Quotient.mk_surjective θ₁
  let hB : Polynomial B := h.map (algebraMap A B)
  have hcomp : (Ideal.Quotient.mk 𝔮).comp (algebraMap A B) =
      (algebraMap (A ⧸ 𝔭) (B ⧸ 𝔮)).comp (Ideal.Quotient.mk 𝔭) := by
    ext a; rfl
  have hθ₂_eval : hB.eval θ₂ ∈ 𝔮 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hev : Ideal.Quotient.mk 𝔮 (hB.eval θ₂) = Polynomial.aeval θ₁ h_bar := by
      rw [← h_map_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
      dsimp only [hB]
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, hθ₂, hcomp]
    rw [hev, minpoly.aeval]
  have hθ₂_deriv : hB.derivative.eval θ₂ ∉ 𝔮 := by
    intro hmem
    apply h_bar_deriv_ne
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
    have hev : Ideal.Quotient.mk 𝔮 (hB.derivative.eval θ₂) = Polynomial.aeval θ₁ h_bar.derivative := by
      rw [← h_map_eq]
      dsimp only [hB]
      rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.eval_map, Polynomial.hom_eval₂, hθ₂, hcomp]
    exact hev.symm.trans hmem
  have hθ₃ : ∃ θ₃ : B, Ideal.Quotient.mk 𝔮 θ₃ = θ₁ ∧ hB.eval θ₃ ∈ 𝔮 ∧ hB.eval θ₃ ∉ 𝔮 ^ 2 ∧
      hB.derivative.eval θ₃ ∉ 𝔮 := by
    by_cases hsq : hB.eval θ₂ ∈ 𝔮 ^ 2
    · obtain ⟨π, hπ_mem, hπ_nsq⟩ := exists_mem_not_mem_sq h𝔮_prime h𝔮_ne
      refine ⟨θ₂ + π, ?_, ?_, ?_, ?_⟩
      · rw [map_add, hθ₂, Ideal.Quotient.eq_zero_iff_mem.mpr hπ_mem, add_zero]
      · have hdvd := pow_two_dvd_eval_add_sub hB θ₂ π
        have hmem_sq : hB.eval (θ₂ + π) - (hB.eval θ₂ + π * hB.derivative.eval θ₂) ∈ 𝔮 ^ 2 := by
          obtain ⟨t, ht⟩ := hdvd
          rw [ht]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ_mem 2)
        have h1 : hB.eval (θ₂ + π) - (hB.eval θ₂ + π * hB.derivative.eval θ₂) ∈ 𝔮 :=
          Ideal.pow_le_self two_ne_zero hmem_sq
        have h2 : hB.eval θ₂ + π * hB.derivative.eval θ₂ ∈ 𝔮 :=
          𝔮.add_mem hθ₂_eval (𝔮.mul_mem_right _ hπ_mem)
        simpa using 𝔮.add_mem h1 h2
      · intro hbad
        have hdvd := pow_two_dvd_eval_add_sub hB θ₂ π
        have hmem_sq : hB.eval (θ₂ + π) - (hB.eval θ₂ + π * hB.derivative.eval θ₂) ∈ 𝔮 ^ 2 := by
          obtain ⟨t, ht⟩ := hdvd
          rw [ht]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ_mem 2)
        have hprod : π * hB.derivative.eval θ₂ ∈ 𝔮 ^ 2 := by
          have hsub : (hB.eval (θ₂ + π) - (hB.eval (θ₂ + π) - (hB.eval θ₂ + π * hB.derivative.eval θ₂))) -
              hB.eval θ₂ = π * hB.derivative.eval θ₂ := by ring
          rw [← hsub]
          exact (𝔮 ^ 2).sub_mem ((𝔮 ^ 2).sub_mem hbad hmem_sq) hsq
        let vq : IsDedekindDomain.HeightOneSpectrum B := ⟨𝔮, h𝔮_prime, h𝔮_ne⟩
        have hπ0 : π ≠ 0 := fun h0 => hπ_nsq (by rw [h0]; exact zero_mem _)
        have hd0 : hB.derivative.eval θ₂ ≠ 0 := fun h0 => hθ₂_deriv (by rw [h0]; exact zero_mem _)
        have hprod0 : π * hB.derivative.eval θ₂ ≠ 0 := mul_ne_zero hπ0 hd0
        have hI1 : Ideal.span {π} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπ0
        have hI2 : Ideal.span {hB.derivative.eval θ₂} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hd0
        have hI12 : Ideal.span {π * hB.derivative.eval θ₂} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hprod0
        have hle_sq : Ideal.span {π * hB.derivative.eval θ₂} ≤ vq.asIdeal ^ 2 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hprod)
        have h2le : 2 ≤ (Associates.mk vq.asIdeal).count (Associates.mk (Ideal.span {π * hB.derivative.eval θ₂})).factors :=
          (count_le_iff_le_pow vq hI12).mpr hle_sq
        rw [← Ideal.span_singleton_mul_span_singleton, count_mul_ideal vq hI1 hI2] at h2le
        have hc2 : (Associates.mk vq.asIdeal).count (Associates.mk (Ideal.span {hB.derivative.eval θ₂})).factors = 0 :=
          count_eq_zero_of_not_le vq hI2 (fun hle => hθ₂_deriv (hle (Ideal.subset_span rfl)))
        have hc1 : (Associates.mk vq.asIdeal).count (Associates.mk (Ideal.span {π})).factors < 2 := by
          by_contra hge
          push Not at hge
          rw [count_le_iff_le_pow vq hI1] at hge
          exact hπ_nsq (hge (Ideal.subset_span rfl))
        omega
      · intro hbad
        have hdvd := pow_two_dvd_eval_add_sub hB.derivative θ₂ π
        have hmem_sq : hB.derivative.eval (θ₂ + π) -
            (hB.derivative.eval θ₂ + π * hB.derivative.derivative.eval θ₂) ∈ 𝔮 ^ 2 := by
          obtain ⟨t, ht⟩ := hdvd
          rw [ht]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ_mem 2)
        have hmem_q : hB.derivative.eval (θ₂ + π) -
            (hB.derivative.eval θ₂ + π * hB.derivative.derivative.eval θ₂) ∈ 𝔮 :=
          Ideal.pow_le_self two_ne_zero hmem_sq
        have hsub : hB.derivative.eval θ₂ =
            hB.derivative.eval (θ₂ + π) -
              (hB.derivative.eval (θ₂ + π) - (hB.derivative.eval θ₂ + π * hB.derivative.derivative.eval θ₂)) -
              π * hB.derivative.derivative.eval θ₂ := by ring
        apply hθ₂_deriv
        rw [hsub]
        exact 𝔮.sub_mem (𝔮.sub_mem hbad hmem_q) (𝔮.mul_mem_right _ hπ_mem)
    · exact ⟨θ₂, hθ₂, hθ₂_eval, hsq, hθ₂_deriv⟩
  obtain ⟨θ₃, hθ₃_mk, hθ₃_eval, hθ₃_nsq, hθ₃_deriv⟩ := hθ₃
  -- CRT to build x₀
  let P_B := IsDedekindDomain.primesOverFinset 𝔭 B
  let ι := Option { Q : P_B // Q.1 ≠ 𝔮 }
  let I_crt : ι → Ideal B := fun
    | none => 𝔮 ^ 2
    | some Q => Q.1.1
  have hpair : Pairwise (Function.onFun IsCoprime I_crt) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some Q =>
        have hQ_mem : Q.1.1 ∈ 𝔭.primesOver B :=
          (IsDedekindDomain.mem_primesOverFinset_iff h𝔭_ne B).mp Q.1.2
        have hQ_prime : Q.1.1.IsPrime := hQ_mem.1
        have hQ_ne : Q.1.1 ≠ ⊥ := by
          intro hbot
          rcases hQ_mem.2 with ⟨hcomap⟩
          rw [hbot] at hcomap
          have : 𝔭 = ⊥ := by
            rw [hcomap]
            ext a
            change a ∈ Ideal.comap (algebraMap A B) ⊥ ↔ a ∈ (⊥ : Ideal A)
            rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot,
              map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)]
          exact h𝔭_ne this
        have hQ_max : Q.1.1.IsMaximal := Ideal.IsPrime.isMaximal hQ_prime hQ_ne
        exact (Ideal.isCoprime_iff_sup_eq.mpr (h𝔮_max.coprime_of_ne hQ_max Q.2.symm)).pow_left
    | some Q₁ =>
      cases j with
      | none =>
        have hQ_mem : Q₁.1.1 ∈ 𝔭.primesOver B :=
          (IsDedekindDomain.mem_primesOverFinset_iff h𝔭_ne B).mp Q₁.1.2
        have hQ_ne : Q₁.1.1 ≠ ⊥ := by
          intro hbot
          rcases hQ_mem.2 with ⟨hcomap⟩
          rw [hbot] at hcomap
          have : 𝔭 = ⊥ := by
            rw [hcomap]
            ext a
            change a ∈ Ideal.comap (algebraMap A B) ⊥ ↔ a ∈ (⊥ : Ideal A)
            rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot,
              map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)]
          exact h𝔭_ne this
        have hQ_max : Q₁.1.1.IsMaximal := Ideal.IsPrime.isMaximal hQ_mem.1 hQ_ne
        exact ((Ideal.isCoprime_iff_sup_eq.mpr (h𝔮_max.coprime_of_ne hQ_max Q₁.2.symm)).pow_left).symm
      | some Q₂ =>
        have hne : Q₁.1.1 ≠ Q₂.1.1 := fun h => hij (congrArg some (Subtype.ext (Subtype.ext h)))
        have hQ1_mem := (IsDedekindDomain.mem_primesOverFinset_iff h𝔭_ne B).mp Q₁.1.2
        have hQ2_mem := (IsDedekindDomain.mem_primesOverFinset_iff h𝔭_ne B).mp Q₂.1.2
        have hQ1_ne : Q₁.1.1 ≠ ⊥ := fun hbot => h𝔭_ne (by
          rcases hQ1_mem.2 with ⟨hcomap⟩
          rw [hbot] at hcomap
          rw [hcomap]
          ext a
          change a ∈ Ideal.comap (algebraMap A B) ⊥ ↔ a ∈ (⊥ : Ideal A)
          rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot,
            map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)])
        have hQ2_ne : Q₂.1.1 ≠ ⊥ := fun hbot => h𝔭_ne (by
          rcases hQ2_mem.2 with ⟨hcomap⟩
          rw [hbot] at hcomap
          rw [hcomap]
          ext a
          change a ∈ Ideal.comap (algebraMap A B) ⊥ ↔ a ∈ (⊥ : Ideal A)
          rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot,
            map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)])
        exact Ideal.isCoprime_iff_sup_eq.mpr
          ((Ideal.IsPrime.isMaximal hQ1_mem.1 hQ1_ne).coprime_of_ne
            (Ideal.IsPrime.isMaximal hQ2_mem.1 hQ2_ne) hne)
  let e_crt := Ideal.quotientInfRingEquivPiQuotient I_crt hpair
  let target : (i : ι) → B ⧸ I_crt i := fun
    | none => Ideal.Quotient.mk (𝔮 ^ 2) θ₃
    | some _ => 0
  obtain ⟨x₀_quot, hx₀_quot⟩ := e_crt.surjective target
  obtain ⟨x₀, hx₀_mk⟩ := Ideal.Quotient.mk_surjective x₀_quot
  have hx₀_q2 : x₀ - θ₃ ∈ 𝔮 ^ 2 := by
    have h0 := congrFun hx₀_quot none
    rw [← hx₀_mk] at h0
    have h1 : Ideal.Quotient.mk (𝔮 ^ 2) x₀ = Ideal.Quotient.mk (𝔮 ^ 2) θ₃ := h0
    rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hx₀_other : ∀ Q ∈ P_B, Q ≠ 𝔮 → x₀ ∈ Q := by
    intro Q hQ hQ_ne
    have h0 := congrFun hx₀_quot (some ⟨⟨Q, hQ⟩, hQ_ne⟩)
    rw [← hx₀_mk] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hp2_ne : 𝔭 ^ 2 ≠ ⊥ := pow_ne_zero 2 h𝔭_ne
  obtain ⟨p, hp_mem, hp_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp2_ne
  obtain ⟨α, hα_top⟩ := exists_integral_primitive_element K L
  let x_fn : ℕ → B := fun k => x₀ + algebraMap A B (p ^ (k + 1)) * α
  have hα_not_fix : ∀ σ ∈ S, σ (algebraMap L E (α : L)) ≠ algebraMap L E (α : L) := by
    intro σ hσS hfix
    exact hS_not_mem σ hσS (fixing_of_adjoin_top K L E (α : L) hα_top σ hfix)
  have h_unique_k : ∀ σ ∈ S, ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      σ (algebraMap L E (x_fn k₁ : L)) = algebraMap L E (x_fn k₁ : L) →
      σ (algebraMap L E (x_fn k₂ : L)) = algebraMap L E (x_fn k₂ : L) → False := by
    intro σ hσS k₁ k₂ hk h1 h2
    have hsub : σ (algebraMap L E (x_fn k₂ : L) - algebraMap L E (x_fn k₁ : L)) =
        algebraMap L E (x_fn k₂ : L) - algebraMap L E (x_fn k₁ : L) := by
      rw [map_sub, h2, h1]
    have hdiff_x : (x_fn k₂ : L) - (x_fn k₁ : L) =
        algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1)) * (α : L) := by
      change algebraMap B L (x_fn k₂) - algebraMap B L (x_fn k₁) =
        algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1)) * (α : L)
      simp only [x_fn, map_add, map_mul, ← IsScalarTower.algebraMap_apply A B L, map_sub]
      change (x₀ : L) + _ - ((x₀ : L) + _) = _
      ring
    have hp_comm : ∀ a : A, σ (algebraMap L E (algebraMap A L a)) = algebraMap L E (algebraMap A L a) := by
      intro a
      rw [IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply K L E, σ.commutes]
    rw [← map_sub (algebraMap L E), hdiff_x, map_mul, map_mul, hp_comm] at hsub
    have hprod0 : algebraMap L E (algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1))) *
        (σ (algebraMap L E (α : L)) - algebraMap L E (α : L)) = 0 := by
      calc algebraMap L E (algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1))) *
            (σ (algebraMap L E (α : L)) - algebraMap L E (α : L))
          = algebraMap L E (algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1))) *
              σ (algebraMap L E (α : L)) -
            algebraMap L E (algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1))) *
              algebraMap L E (α : L) := by ring
        _ = 0 := sub_eq_zero.mpr hsub
    have hp_diff0 : p ^ (k₂ + 1) - p ^ (k₁ + 1) ≠ 0 := by
      intro heq
      have hfactor : p ^ (k₂ + 1) - p ^ (k₁ + 1) = p ^ (k₁ + 1) * (p ^ (k₂ - k₁) - 1) := by
        have hk_add : k₁ + 1 + (k₂ - k₁) = k₂ + 1 := by omega
        rw [mul_sub, mul_one, ← pow_add, hk_add]
      rw [hfactor] at heq
      have hsub1 : p ^ (k₂ - k₁) - 1 = 0 :=
        (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hp_ne0)
      have h1 : (1 : A) = p ^ (k₂ - k₁) := (sub_eq_zero.mp hsub1).symm
      have hp_p : p ∈ 𝔭 := Ideal.pow_le_self two_ne_zero hp_mem
      have hpow_p : p ^ (k₂ - k₁) ∈ 𝔭 :=
        Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hp_p (k₂ - k₁))
      rw [← h1] at hpow_p
      exact h𝔭_prime.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr hpow_p)
    have hcoeff_ne0 : algebraMap L E (algebraMap A L (p ^ (k₂ + 1) - p ^ (k₁ + 1))) ≠ 0 := by
      intro h0
      apply hp_diff0
      apply FaithfulSMul.algebraMap_injective A K
      apply FaithfulSMul.algebraMap_injective K L
      apply FaithfulSMul.algebraMap_injective L E
      rw [← IsScalarTower.algebraMap_apply A K L]
      simpa using h0
    exact hα_not_fix σ hσS (sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hcoeff_ne0))
  let bad : Finset ℕ := S.attach.image fun σ =>
    if h : ∃ k : ℕ, σ.1 (algebraMap L E (x_fn k : L)) = algebraMap L E (x_fn k : L)
    then Nat.find h else 0
  obtain ⟨k, hk_not_bad⟩ := Infinite.exists_notMem_finset bad
  let x := x_fn k
  have hx_not_fix : ∀ σ ∈ S, σ (algebraMap L E (x : L)) ≠ algebraMap L E (x : L) := by
    intro σ hσS heq
    have hex : ∃ m : ℕ, σ (algebraMap L E (x_fn m : L)) = algebraMap L E (x_fn m : L) := ⟨k, heq⟩
    let m0 := Nat.find hex
    have hm0_eq : σ (algebraMap L E (x_fn m0 : L)) = algebraMap L E (x_fn m0 : L) :=
      Nat.find_spec hex
    have hm0_le : m0 ≤ k := Nat.find_min' hex heq
    have hm0_ne : m0 ≠ k := by
      intro heq_k
      apply hk_not_bad
      rw [← heq_k]
      refine Finset.mem_image.mpr ⟨⟨σ, hσS⟩, Finset.mem_attach S ⟨σ, hσS⟩, ?_⟩
      simp [hex, m0]
    exact h_unique_k σ hσS m0 k (lt_of_le_of_ne hm0_le hm0_ne) hm0_eq heq
  have hx_diff_θ₃ : x - θ₃ ∈ 𝔮 ^ 2 := by
    have hrew : x - θ₃ = (x₀ - θ₃) + algebraMap A B (p ^ (k + 1)) * α := by
      simp [x, x_fn]; ring
    rw [hrew]
    refine (𝔮 ^ 2).add_mem hx₀_q2 ((𝔮 ^ 2).mul_mem_right _ ?_)
    have hp_p2 : algebraMap A B p ∈ 𝔮 ^ 2 := by
      have hmap_le : (𝔭 ^ 2).map (algebraMap A B) ≤ 𝔮 ^ 2 := by
        rw [Ideal.map_pow, sq, sq]
        exact Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le
      exact hmap_le (Ideal.mem_map_of_mem _ hp_mem)
    have : p ^ (k + 1) = p * p ^ k := pow_succ' p k
    rw [this, map_mul]
    exact (𝔮 ^ 2).mul_mem_right _ hp_p2
  refine ⟨x, h, h_monic, hh0_not_mem, ?_, ?_, ?_, ?_, ?_, hx_not_fix,
    adjoin_eq_top_of_not_fixed K L E S hS_rep (x : L) hx_not_fix⟩
  · have hdvd : x - θ₃ ∣ hB.eval x - hB.eval θ₃ := Polynomial.sub_dvd_eval_sub x θ₃ hB
    have hsub_q : hB.eval x - hB.eval θ₃ ∈ 𝔮 := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht]
      exact 𝔮.mul_mem_right _ (Ideal.pow_le_self two_ne_zero hx_diff_θ₃)
    have hx_evalB : hB.eval x ∈ 𝔮 := by
      simpa only [sub_add_cancel] using 𝔮.add_mem hsub_q hθ₃_eval
    simpa [hB, Polynomial.aeval_def, Polynomial.eval_map] using hx_evalB
  · have hdvd : x - θ₃ ∣ hB.eval x - hB.eval θ₃ := Polynomial.sub_dvd_eval_sub x θ₃ hB
    have hsub_q2 : hB.eval x - hB.eval θ₃ ∈ 𝔮 ^ 2 := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht]
      exact (𝔮 ^ 2).mul_mem_right _ hx_diff_θ₃
    intro hbad
    apply hθ₃_nsq
    have : hB.eval θ₃ = hB.eval x - (hB.eval x - hB.eval θ₃) := by ring
    rw [this]
    have hbadB : hB.eval x ∈ 𝔮 ^ 2 := by
      simpa [hB, Polynomial.aeval_def, Polynomial.eval_map] using hbad
    exact (𝔮 ^ 2).sub_mem hbadB hsub_q2
  · have hdvd : x - θ₃ ∣ hB.derivative.eval x - hB.derivative.eval θ₃ :=
      Polynomial.sub_dvd_eval_sub x θ₃ hB.derivative
    have hsub_q : hB.derivative.eval x - hB.derivative.eval θ₃ ∈ 𝔮 := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht]
      exact 𝔮.mul_mem_right _ (Ideal.pow_le_self two_ne_zero hx_diff_θ₃)
    intro hbad
    apply hθ₃_deriv
    have : hB.derivative.eval θ₃ = hB.derivative.eval x - (hB.derivative.eval x - hB.derivative.eval θ₃) := by ring
    rw [this]
    have hbadB : hB.derivative.eval x ∈ 𝔮 := by
      simpa [hB, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map] using hbad
    exact 𝔮.sub_mem hbadB hsub_q
  · intro b
    have hx_mk : Ideal.Quotient.mk 𝔮 x = θ₁ := by
      rw [← hθ₃_mk, Ideal.Quotient.eq]
      exact Ideal.pow_le_self two_ne_zero hx_diff_θ₃
    have hb_mem : Ideal.Quotient.mk 𝔮 b ∈ Algebra.adjoin (A ⧸ 𝔭) {θ₁} := by
      have halg_top : Algebra.adjoin (A ⧸ 𝔭) {θ₁} = ⊤ := by
        rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun y hy => by rcases Set.mem_singleton_iff.mp hy with rfl; exact h_bar_int.isAlgebraic), hθ₁_top]
        rfl
      rw [halg_top]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb_mem
    obtain ⟨p_bar, hp_bar⟩ := hb_mem
    let p_A : Polynomial A := ∑ i ∈ Finset.range (p_bar.natDegree + 1),
      Polynomial.C (Classical.choose (Ideal.Quotient.mk_surjective (p_bar.coeff i))) * Polynomial.X ^ i
    have hp_A_map : p_A.map (Ideal.Quotient.mk 𝔭) = p_bar := by
      ext m
      rw [Polynomial.coeff_map]
      by_cases hm : m < p_bar.natDegree + 1
      · have hcoeff : p_A.coeff m = Classical.choose (Ideal.Quotient.mk_surjective (p_bar.coeff m)) := by
          simp only [p_A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single m]
          · simp
          · intro i _ him; simp [him.symm]
          · intro hmn; exact False.elim (hmn (Finset.mem_range.mpr hm))
        rw [hcoeff]
        exact Classical.choose_spec (Ideal.Quotient.mk_surjective (p_bar.coeff m))
      · have hcoeff : p_A.coeff m = 0 := by
          simp only [p_A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          exact Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
        rw [hcoeff, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    let r : B := Polynomial.aeval x p_A
    refine ⟨r, ?_, ?_⟩
    · exact Algebra.adjoin_singleton_eq_range_aeval A x ▸ ⟨p_A, rfl⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hp_bar, ← hp_A_map]
      dsimp only [r]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.aeval_def, Polynomial.hom_eval₂, hx_mk, hcomp]
  · intro Q hQ hQ_ne
    have hx₀_Q : x₀ ∈ Q := hx₀_other Q hQ hQ_ne
    have hQ_mem := (IsDedekindDomain.mem_primesOverFinset_iff h𝔭_ne B).mp hQ
    rcases hQ_mem.2 with ⟨hQ_over⟩
    have hQ_over' : Ideal.comap (algebraMap A B) Q = 𝔭 := hQ_over.symm
    have hp_p : p ∈ 𝔭 := Ideal.pow_le_self two_ne_zero hp_mem
    have hp_Q : algebraMap A B (p ^ (k + 1)) ∈ Q := by
      have : p ^ (k + 1) ∈ 𝔭 :=
        Ideal.pow_le_self (Nat.succ_ne_zero k) (Ideal.pow_mem_pow hp_p (k + 1))
      rw [← hQ_over', Ideal.mem_comap] at this
      exact this
    exact Q.add_mem hx₀_Q (Q.mul_mem_right _ hp_Q)

lemma conductor_not_mem_of_subalgebra
    (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L]
    (𝔮 : Ideal (NumberField.RingOfIntegers L))
    (h𝔮_prime : 𝔮.IsPrime)
    (x : NumberField.RingOfIntegers L)
    (R₀ : Subalgebra (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
    (hR₀_eq : R₀ = Algebra.adjoin (NumberField.RingOfIntegers K) ({x} : Set (NumberField.RingOfIntegers L)))
    (hmap_m : (Ideal.comap R₀.val 𝔮).map R₀.val = 𝔮)
    (hx_gen : ∀ b : NumberField.RingOfIntegers L, ∃ r ∈ R₀, b - r ∈ 𝔮) :
    ∃ s ∈ Algebra.adjoin (NumberField.RingOfIntegers K) ({x} : Set (NumberField.RingOfIntegers L)),
      s ∈ conductor (NumberField.RingOfIntegers K) x ∧ s ∉ 𝔮 := by
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  let 𝔪 : Ideal R₀ := Ideal.comap R₀.val 𝔮
  let R₀_mod : Submodule R₀ B := LinearMap.range (Algebra.linearMap R₀ B)
  let M := B ⧸ R₀_mod
  have hM_fg : (⊤ : Submodule R₀ M).FG := by
    have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
    have : Module.Finite R₀ B := Module.Finite.of_restrictScalars_finite A R₀ B
    have htop_eq : (⊤ : Submodule R₀ M) = Submodule.map (Submodule.mkQ R₀_mod) ⊤ := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    rw [htop_eq]
    exact Module.Finite.fg_top.map _
  have hM_le : (⊤ : Submodule R₀ M) ≤ 𝔪 • (⊤ : Submodule R₀ M) := by
    let N : Submodule R₀ B :=
      { carrier := { y : B | ∀ c : B, c * y ∈ (𝔪 • (⊤ : Submodule R₀ B) : Submodule R₀ B) }
        add_mem' := fun hu hv c => by
          rw [mul_add]
          exact Submodule.add_mem _ (hu c) (hv c)
        zero_mem' := fun c => by
          rw [mul_zero]
          exact Submodule.zero_mem _
        smul_mem' := fun r y hy c => by
          have hrew : c * (r • y) = r • (c * y) := by
            change c * (algebraMap R₀ B r * y) = algebraMap R₀ B r * (c * y)
            ring
          rw [hrew]
          exact Submodule.smul_mem _ r (hy c) }
    have hsmul_le_N : (𝔪 • (⊤ : Submodule R₀ B) : Submodule R₀ B) ≤ N :=
      Submodule.smul_le.mpr fun m hm t _ c => by
        have hrew : c * (m • t) = m • (c * t) := by
          change c * (algebraMap R₀ B m * t) = algebraMap R₀ B m * (c * t)
          ring
        rw [hrew]
        exact Submodule.smul_mem_smul hm trivial
    let J_sub : Ideal B :=
      { carrier := (𝔪 • (⊤ : Submodule R₀ B) : Submodule R₀ B)
        add_mem' := Submodule.add_mem _
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun c _ hy => hsmul_le_N hy c }
    have hleJ : 𝔮 ≤ J_sub := by
      rw [← hmap_m, Ideal.map_le_iff_le_comap]
      intro m hm
      change (m : B) ∈ (𝔪 • (⊤ : Submodule R₀ B) : Submodule R₀ B)
      have h1 : (m : B) = m • (1 : B) := by
        change (m : B) = algebraMap R₀ B m * 1
        rw [mul_one]
        rfl
      rw [h1]
      exact Submodule.smul_mem_smul hm trivial
    intro z _
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨r, hr_mem, hbr⟩ := hx_gen b
    have hbr_mem : b - r ∈ (𝔪 • (⊤ : Submodule R₀ B) : Submodule R₀ B) := hleJ hbr
    have hmk : Submodule.Quotient.mk (p := R₀_mod) b = Submodule.Quotient.mk (p := R₀_mod) (b - r) := by
      symm
      rw [Submodule.Quotient.eq]
      have : (b - r) - b = -r := by ring
      rw [this]
      exact R₀_mod.neg_mem ⟨⟨r, hr_mem⟩, rfl⟩
    rw [hmk]
    change Submodule.mkQ R₀_mod (b - r) ∈ 𝔪 • (⊤ : Submodule R₀ M)
    have htop_eq : (⊤ : Submodule R₀ M) = Submodule.map (Submodule.mkQ R₀_mod) ⊤ := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    rw [htop_eq, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem hbr_mem
  obtain ⟨s, hs_sub, hs_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ hM_fg hM_le
  refine ⟨(s : B), hR₀_eq ▸ s.2, ?_, ?_⟩
  · rw [mem_conductor_iff]
    intro b
    have h0 : s • Submodule.Quotient.mk (p := R₀_mod) b = 0 := hs_ann _ trivial
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    rw [← hR₀_eq]
    rcases h0 with ⟨r, hr⟩
    have hsb : (s : B) * b = (r : B) := by
      change s • b = Algebra.linearMap R₀ B r
      exact hr.symm
    rw [hsb]
    exact r.2
  · intro hs_q
    have hs_m : s ∈ 𝔪 := hs_q
    have h1_m : (1 : R₀) ∈ 𝔪 := by
      have hsub_eq : s - (s - 1) = (1 : R₀) := by ring
      rw [← hsub_eq]
      exact 𝔪.sub_mem hs_m hs_sub
    rw [Ideal.mem_comap, map_one] at h1_m
    exact h𝔮_prime.ne_top ((Ideal.eq_top_iff_one 𝔮).mpr h1_m)

lemma conductor_not_mem_of_local_gen
    (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L]
    (𝔮 : Ideal (NumberField.RingOfIntegers L))
    (h𝔮_prime : 𝔮.IsPrime) (h𝔮_ne : 𝔮 ≠ ⊥)
    (x : NumberField.RingOfIntegers L) (h : Polynomial (NumberField.RingOfIntegers K))
    (hh0 : h.eval 0 ∉ Ideal.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) 𝔮)
    (hx_eval : Polynomial.aeval x (h.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ∈ 𝔮)
    (hx_nsq : Polynomial.aeval x (h.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ∉ 𝔮 ^ 2)
    (hx_gen : ∀ b : NumberField.RingOfIntegers L, ∃ r ∈ Algebra.adjoin (NumberField.RingOfIntegers K) ({x} : Set (NumberField.RingOfIntegers L)), b - r ∈ 𝔮)
    (hx_other : ∀ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) 𝔮) (NumberField.RingOfIntegers L),
      Q ≠ 𝔮 → x ∈ Q) :
    ∃ s ∈ Algebra.adjoin (NumberField.RingOfIntegers K) ({x} : Set (NumberField.RingOfIntegers L)),
      s ∈ conductor (NumberField.RingOfIntegers K) x ∧ s ∉ 𝔮 := by
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  let 𝔭 := Ideal.comap (algebraMap A B) 𝔮
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  have : NoZeroSMulDivisors A B := noZeroSMulDivisors_ringOfIntegers K L
  have h𝔭_ne : 𝔭 ≠ ⊥ := comap_ne_bot_of_isIntegral h𝔮_ne
  have h𝔭_prime : 𝔭.IsPrime := h𝔮_prime.comap _
  have h𝔭_max : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal h𝔭_prime h𝔭_ne
  have h𝔮_max : 𝔮.IsMaximal := Ideal.IsPrime.isMaximal h𝔮_prime h𝔮_ne
  let R₀ := Algebra.adjoin A ({x} : Set B)
  let 𝔪 : Ideal R₀ := Ideal.comap R₀.val 𝔮
  let c_elt : B := Polynomial.aeval x (h.map (algebraMap A B))
  let xR₀ : R₀ := ⟨x, Algebra.subset_adjoin rfl⟩
  let cR₀ : R₀ := Polynomial.aeval xR₀ (h.map (algebraMap A R₀))
  have hc_val : (cR₀ : B) = c_elt := by
    dsimp only [cR₀, c_elt]
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap]
    exact (Polynomial.aeval_algHom_apply R₀.val xR₀ h).symm
  have hc_val' : R₀.val cR₀ = c_elt := hc_val
  have hc_mem : cR₀ ∈ 𝔪 := by
    rw [Ideal.mem_comap, hc_val']
    exact hx_eval
  have hp_le : 𝔭.map (algebraMap A B) ⊔ Ideal.span {c_elt} = 𝔮 := by
    let I := 𝔭.map (algebraMap A B) ⊔ Ideal.span {c_elt}
    have hI_le : I ≤ 𝔮 := sup_le Ideal.map_comap_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_eval))
    have hc0 : c_elt ≠ 0 := fun h0 => hx_nsq (by change c_elt ∈ 𝔮 ^ 2; rw [h0]; exact zero_mem _)
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      apply hc0
      have : c_elt ∈ I := Ideal.mem_sup_right (Ideal.subset_span rfl)
      rwa [hbot, Ideal.mem_bot] at this
    refine ideal_eq_of_forall_count hI_ne h𝔮_ne fun w => ?_
    by_cases hwq : w.asIdeal = 𝔮
    · have h1 : 1 ≤ (Associates.mk w.asIdeal).count (Associates.mk I).factors := by
        rw [count_le_iff_le_pow w hI_ne, pow_one, hwq]
        exact hI_le
      have h2 : (Associates.mk w.asIdeal).count (Associates.mk I).factors < 2 := by
        by_contra hge
        push Not at hge
        rw [count_le_iff_le_pow w hI_ne, hwq] at hge
        exact hx_nsq (hge (Ideal.mem_sup_right (Ideal.subset_span rfl)))
      have hq1 : (Associates.mk w.asIdeal).count (Associates.mk 𝔮).factors = 1 := by
        have hq_ge : 1 ≤ (Associates.mk w.asIdeal).count (Associates.mk 𝔮).factors := by
          rw [count_le_iff_le_pow w h𝔮_ne, pow_one, hwq]
        have hq_lt : (Associates.mk w.asIdeal).count (Associates.mk 𝔮).factors < 2 := by
          by_contra hge
          push Not at hge
          rw [count_le_iff_le_pow w h𝔮_ne, hwq] at hge
          obtain ⟨π, hπ_mem, hπ_nsq⟩ := exists_mem_not_mem_sq h𝔮_prime h𝔮_ne
          exact hπ_nsq (hge hπ_mem)
        exact le_antisymm (Nat.lt_succ_iff.mp hq_lt) hq_ge
      rw [hq1]
      exact le_antisymm (Nat.lt_succ_iff.mp h2) h1
    · have hq0 : (Associates.mk w.asIdeal).count (Associates.mk 𝔮).factors = 0 :=
        count_eq_zero_of_not_le w h𝔮_ne fun hle => hwq (h𝔮_max.eq_of_le w.isPrime.ne_top hle).symm
      rw [hq0]
      apply count_eq_zero_of_not_le w hI_ne
      intro hle
      by_cases hwp : Ideal.comap (algebraMap A B) w.asIdeal = 𝔭
      · have hw_over : w.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭 B :=
          (IsDedekindDomain.mem_primesOverFinset_iff h𝔭_ne B).mpr ⟨w.isPrime, ⟨hwp.symm⟩⟩
        have hxw : x ∈ w.asIdeal := hx_other w.asIdeal hw_over hwq
        have hc_w : c_elt ∈ w.asIdeal := hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
        have hX : Polynomial.X ∣ h - Polynomial.C (h.eval 0) := by
          rw [Polynomial.X_dvd_iff]
          simp [Polynomial.coeff_zero_eq_eval_zero]
        obtain ⟨q_pol, hq_pol⟩ := hX
        have hc_eq : c_elt - algebraMap A B (h.eval 0) =
            x * Polynomial.aeval x q_pol := by
          have h1 := congrArg (Polynomial.aeval x) hq_pol
          simp only [map_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at h1
          simpa [c_elt, Polynomial.aeval_map_algebraMap] using h1
        have hdiff_w : c_elt - algebraMap A B (h.eval 0) ∈ w.asIdeal := by
          rw [hc_eq]; exact w.asIdeal.mul_mem_right _ hxw
        have hh0_w : algebraMap A B (h.eval 0) ∈ w.asIdeal := by
          have := w.asIdeal.sub_mem hc_w hdiff_w
          simpa using this
        apply hh0
        change h.eval 0 ∈ 𝔭
        rw [← hwp, Ideal.mem_comap]
        exact hh0_w
      · have hpw_not : ¬ 𝔭 ≤ Ideal.comap (algebraMap A B) w.asIdeal := by
          intro hp_le_w
          apply hwp
          have hcw_prime : (Ideal.comap (algebraMap A B) w.asIdeal).IsPrime := w.isPrime.comap _
          exact (h𝔭_max.eq_of_le hcw_prime.ne_top hp_le_w).symm
        apply hpw_not
        rw [← Ideal.map_le_iff_le_comap]
        exact le_trans le_sup_left hle
  have hmap_m : 𝔪.map R₀.val = 𝔮 := by
    refine le_antisymm Ideal.map_comap_le ?_
    rw [← hp_le]
    refine sup_le ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, ← AlgHom.commutes R₀.val a]
      exact Ideal.mem_map_of_mem R₀.val (by
        rw [Ideal.mem_comap, AlgHom.commutes]
        exact ha)
    · rw [← hc_val']
      exact Ideal.mem_map_of_mem _ hc_mem
  exact conductor_not_mem_of_subalgebra K L 𝔮 h𝔮_prime x R₀ rfl hmap_m hx_gen

lemma card_rep_add_one
    (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [IsGalois K E]
    (S : Finset (E ≃ₐ[K] E))
    (hS_not_mem : ∀ σ ∈ S, σ ∉ intermediateSubgroup K L E)
    (hS_rep : ∀ q : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E, q ≠ QuotientGroup.mk 1 →
      ∃! σ, σ ∈ S ∧ (σ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) = q) :
    S.card + 1 = Module.finrank K L := by
  classical
  let H := intermediateSubgroup K L E
  let ι : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  let L_img : IntermediateField K E := AlgHom.fieldRange ι
  have hS_equiv : Option S ≃ ((E ≃ₐ[K] E) ⧸ H) :=
    { toFun := fun
        | none => QuotientGroup.mk 1
        | some σ => (σ.1 : (E ≃ₐ[K] E) ⧸ H)
      invFun := fun q =>
        if h : q = QuotientGroup.mk 1 then none
        else some ⟨Classical.choose (hS_rep q h).exists,
          (Classical.choose_spec (hS_rep q h).exists).1⟩
      left_inv := fun
        | none => by simp
        | some σ => by
          have hq : (σ.1 : (E ≃ₐ[K] E) ⧸ H) ≠ QuotientGroup.mk 1 := fun h =>
            hS_not_mem σ.1 σ.2 (by rwa [QuotientGroup.eq, mul_one, inv_mem_iff] at h)
          dsimp only
          rw [dif_neg hq]
          congr 1
          ext1
          exact (hS_rep _ hq).unique
            (Classical.choose_spec (hS_rep _ hq).exists) ⟨σ.2, rfl⟩
      right_inv := fun q => by
        by_cases h : q = QuotientGroup.mk 1
        · subst h; simp
        · simp only [dif_neg h]
          exact (Classical.choose_spec (hS_rep q h).exists).2 }
  have hcard_Q : S.card + 1 = Nat.card ((E ≃ₐ[K] E) ⧸ H) := by
    rw [← Nat.card_congr hS_equiv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have e_H : H ≃ (E ≃ₐ[L_img] E) :=
    { toFun := fun σ =>
        { toFun := σ.1
          invFun := σ.1.symm
          left_inv := σ.1.left_inv
          right_inv := σ.1.right_inv
          map_mul' := σ.1.map_mul'
          map_add' := σ.1.map_add'
          commutes' := fun y => σ.2 y }
      invFun := fun τ =>
        ⟨{ toFun := τ
           invFun := τ.symm
           left_inv := τ.left_inv
           right_inv := τ.right_inv
           map_mul' := τ.map_mul'
           map_add' := τ.map_add'
           commutes' := fun k => by
             have hk : algebraMap K E k ∈ L_img :=
               ⟨algebraMap K L k, (IsScalarTower.algebraMap_apply K L E k).symm⟩
             exact τ.commutes ⟨algebraMap K E k, hk⟩ },
          fun y => τ.commutes y⟩
      left_inv := fun σ => by ext x; rfl
      right_inv := fun τ => by ext x; rfl }
  have hcard_H : Nat.card H = Module.finrank L_img E := by
    rw [Nat.card_congr e_H, IsGalois.card_aut_eq_finrank L_img E]
  have hcard_G : Nat.card (E ≃ₐ[K] E) = Module.finrank K E :=
    IsGalois.card_aut_eq_finrank K E
  have hmul_G : Nat.card H * Nat.card ((E ≃ₐ[K] E) ⧸ H) = Nat.card (E ≃ₐ[K] E) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index H
  have e_L : L ≃ₗ[K] L_img :=
    LinearEquiv.ofBijective
      (ι.toLinearMap.codRestrict L_img.toSubmodule fun l => ⟨l, rfl⟩)
      ⟨fun a b hab => ι.injective (congrArg Subtype.val hab),
       fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  have hfin_L : Module.finrank K L = Module.finrank K L_img := e_L.finrank_eq
  have hmul_E : Module.finrank K L_img * Module.finrank L_img E = Module.finrank K E :=
    Module.finrank_mul_finrank K L_img E
  have hpos : 0 < Module.finrank L_img E := Module.finrank_pos
  rw [hcard_H, hcard_G, ← hmul_E] at hmul_G
  have heq_idx : Nat.card ((E ≃ₐ[K] E) ⧸ H) = Module.finrank K L_img :=
    mul_left_cancel₀ hpos.ne' (hmul_G.trans (mul_comm _ _))
  rw [hcard_Q, heq_idx, hfin_L]

lemma minpoly_factorization
    (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [IsGalois K E]
    (S : Finset (E ≃ₐ[K] E))
    (hS_not_mem : ∀ σ ∈ S, σ ∉ intermediateSubgroup K L E)
    (hS_rep : ∀ q : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E, q ≠ QuotientGroup.mk 1 →
      ∃! σ, σ ∈ S ∧ (σ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) = q)
    (x : NumberField.RingOfIntegers L)
    (hx_not_fix : ∀ σ ∈ S, σ (algebraMap L E (x : L)) ≠ algebraMap L E (x : L))
    (hx_top : IntermediateField.adjoin K {(x : L)} = ⊤) :
    algebraMap (NumberField.RingOfIntegers L) (NumberField.RingOfIntegers E)
        (Polynomial.aeval x (minpoly (NumberField.RingOfIntegers K) x).derivative) =
      ∏ σ ∈ S,
        (algebraMap (NumberField.RingOfIntegers L) (NumberField.RingOfIntegers E) x - sigmaB σ x) := by
  classical
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  let C := NumberField.RingOfIntegers E
  let xC : C := algebraMap B C x
  let xE : E := algebraMap L E (x : L)
  have hxC_coe : (xC : E) = xE :=
    IsScalarTower.algebraMap_apply B L E x
  let fA := minpoly A x
  let fK := minpoly K (x : L)
  let fE : Polynomial E := fK.map (algebraMap K E)
  let fC : Polynomial C := fA.map (algebraMap A C)
  have hfK_int : IsIntegral K (x : L) := Algebra.IsIntegral.isIntegral (x : L)
  have hfA_int : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  have hfK_eq : fK = fA.map (algebraMap A K) := by
    simpa [fK, fA] using
      (minpoly.isIntegrallyClosed_eq_field_fractions K L hfA_int)
  have hf_deg : S.card + 1 = fK.natDegree := by
    rw [card_rep_add_one K L E S hS_not_mem hS_rep]
    have h1 := IntermediateField.adjoin.finrank hfK_int
    have h2 : Module.finrank K ↥(IntermediateField.adjoin K {(x : L)}) = Module.finrank K L := by
      rw [hx_top]
      exact (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finrank_eq
    exact h2.symm.trans h1
  have hfix_sub : ∀ τ : E ≃ₐ[K] E, τ xE = xE → τ ∈ intermediateSubgroup K L E :=
    fixing_of_adjoin_top K L E (x : L) hx_top
  have hS_inj : Set.InjOn (fun σ : E ≃ₐ[K] E => σ xE) S := by
    intro σ₁ h1 σ₂ h2 h12
    have h12' : σ₁ xE = σ₂ xE := h12
    have hinv : (σ₁⁻¹ * σ₂) xE = xE := by
      change σ₁.symm (σ₂ xE) = xE
      rw [← h12', σ₁.symm_apply_apply]
    have hmemH : σ₁⁻¹ * σ₂ ∈ intermediateSubgroup K L E := hfix_sub _ hinv
    have hq_eq : (σ₁ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) =
        (σ₂ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) := by
      rw [QuotientGroup.eq]
      exact hmemH
    have hq_ne : (σ₁ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) ≠ QuotientGroup.mk 1 := fun h =>
      hS_not_mem σ₁ h1 (by rwa [QuotientGroup.eq, mul_one, inv_mem_iff] at h)
    exact (hS_rep _ hq_ne).unique ⟨h1, rfl⟩ ⟨h2, hq_eq.symm⟩
  have hxE_not_img : xE ∉ S.image (fun σ : E ≃ₐ[K] E => σ xE) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨σ, hσS, hσeq⟩
    exact hx_not_fix σ hσS hσeq
  let R : Finset E := insert xE (S.image (fun σ : E ≃ₐ[K] E => σ xE))
  have hR_card : R.card = fE.natDegree := by
    rw [Finset.card_insert_of_notMem hxE_not_img, Finset.card_image_of_injOn hS_inj, hf_deg]
    exact ((minpoly.monic hfK_int).natDegree_map (algebraMap K E)).symm
  have hR_roots : ∀ r ∈ R, fE.IsRoot r := by
    have hxE_root : fE.IsRoot xE := by
      rw [Polynomial.IsRoot]
      dsimp only [fE]
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      change Polynomial.aeval ((IsScalarTower.toAlgHom K L E) (x : L)) fK = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hm
    · exact hxE_root
    · rcases Finset.mem_image.mp hm with ⟨σ, _, rfl⟩
      rw [Polynomial.IsRoot]
      dsimp only [fE]
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
      have h0 : Polynomial.aeval xE fK = 0 := by
        simpa [Polynomial.IsRoot, fE, Polynomial.eval_map, Polynomial.aeval_def] using hxE_root
      rw [h0, map_zero]
  have hdvd_finset : ∀ s : Finset E, (∀ r ∈ s, fE.IsRoot r) →
      (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ fE := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨g, hg⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have ha_root : fE.IsRoot a := hs a (Finset.mem_insert_self a s)
      have ha_eval : (∏ r ∈ s, (a - r)) * g.eval a = 0 := by
        have h1 := congrArg (Polynomial.eval a) hg
        simpa [ha_root.eq_zero, Polynomial.eval_prod] using h1.symm
      have hprod_ne : (∏ r ∈ s, (a - r)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro r hr h0
        exact ha (sub_eq_zero.mp h0 ▸ hr)
      have hg_root : Polynomial.X - Polynomial.C a ∣ g :=
        Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp ha_eval).resolve_left hprod_ne)
      obtain ⟨q, hq⟩ := hg_root
      refine ⟨q, ?_⟩
      rw [hg, hq]
      ring
  obtain ⟨q, hq⟩ := hdvd_finset R hR_roots
  let P_R : Polynomial E := ∏ r ∈ R, (Polynomial.X - Polynomial.C r)
  have hP_monic : P_R.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hfE_monic : fE.Monic := (minpoly.monic hfK_int).map (algebraMap K E)
  have hq_monic : q.Monic := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hfE_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hP_monic.ne_zero hq_monic.ne_zero] at hdeg
    have hP_deg : P_R.natDegree = R.card := by
      dsimp only [P_R]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp
    rw [hP_deg, hR_card] at hdeg
    omega
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  have hfE_prod : fE = (Polynomial.X - Polynomial.C xE) * ∏ σ ∈ S, (Polynomial.X - Polynomial.C (σ xE)) := by
    rw [hq, hq_one, mul_one]
    dsimp only [R]
    rw [Finset.prod_insert hxE_not_img, Finset.prod_image hS_inj]
  have hfC_prod : fC = (Polynomial.X - Polynomial.C xC) * ∏ σ ∈ S, (Polynomial.X - Polynomial.C (sigmaB σ x)) := by
    apply Polynomial.map_injective (algebraMap C E) (FaithfulSMul.algebraMap_injective C E)
    have hlhs : fC.map (algebraMap C E) = fE := by
      dsimp only [fC, fE]
      rw [hfK_eq, Polynomial.map_map, Polynomial.map_map]
      congr 1
    have hC_coe : ∀ c : C, algebraMap C E c = (c : E) := fun _ => rfl
    have hrhs : ((Polynomial.X - Polynomial.C xC) *
        ∏ σ ∈ S, (Polynomial.X - Polynomial.C (sigmaB σ x))).map (algebraMap C E) =
        (Polynomial.X - Polynomial.C xE) * ∏ σ ∈ S, (Polynomial.X - Polynomial.C (σ xE)) := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_prod, hC_coe, hxC_coe]
      rfl
    rw [hlhs, hrhs, hfE_prod]
  have hderiv := congrArg Polynomial.derivative hfC_prod
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at hderiv
  have heval := congrArg (Polynomial.eval xC) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod] at heval
  have hlhs_eval : fC.derivative.eval xC = algebraMap B C (Polynomial.aeval x fA.derivative) := by
    dsimp only [fC, xC]
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun a => IsScalarTower.algebraMap_apply A B C a
  exact hlhs_eval.symm.trans heval

theorem solution_aux :
    ∀ (K L E : Type) [Field K] [Field L] [Field E]
      [NumberField K] [NumberField L] [NumberField E]
      [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
      [IsGalois K E]
      (S : Finset (E ≃ₐ[K] E)),
      (∀ σ ∈ S, σ ∉ intermediateSubgroup K L E) →
      (∀ q : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E, q ≠ QuotientGroup.mk 1 →
        ∃! σ, σ ∈ S ∧ (σ : (E ≃ₐ[K] E) ⧸ intermediateSubgroup K L E) = q) →
      Ideal.map (algebraMap (NumberField.RingOfIntegers L) (NumberField.RingOfIntegers E))
        (differentIdeal (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) =
        ∏ σ ∈ S, diffGenIdeal K L E σ := by
  classical
  intro K L E _ _ _ _ _ _ _ _ _ _ _ S hS_not_mem hS_rep
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  let C := NumberField.RingOfIntegers E
  have : NoZeroSMulDivisors A B := noZeroSMulDivisors_ringOfIntegers K L
  have : NoZeroSMulDivisors B C := noZeroSMulDivisors_ringOfIntegers L E
  have hdiff_ne : differentIdeal A B ≠ ⊥ := differentIdeal_ne_bot
  have hLHS_ne : Ideal.map (algebraMap B C) (differentIdeal A B) ≠ ⊥ := by
    intro hbot
    obtain ⟨y, hy_diff, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdiff_ne
    have hyC : algebraMap B C y = 0 := by
      rw [← Ideal.mem_bot, ← hbot]
      exact Ideal.mem_map_of_mem _ hy_diff
    exact hy0 (FaithfulSMul.algebraMap_injective B C (by rw [hyC, map_zero]))
  have hJ_ne : ∀ σ ∈ S, diffGenIdeal K L E σ ≠ ⊥ := by
    intro σ hσS hbot
    obtain ⟨α, hα_top⟩ := exists_integral_primitive_element K L
    have hα_not : σ (algebraMap L E (α : L)) ≠ algebraMap L E (α : L) := by
      intro hfix
      exact hS_not_mem σ hσS (fixing_of_adjoin_top K L E (α : L) hα_top σ hfix)
    let c : C := algebraMap B C α - sigmaB σ α
    have hc_coe : (c : E) = algebraMap L E (α : L) - σ (algebraMap L E (α : L)) := by
      change algebraMap C E (algebraMap B C α - sigmaB σ α) = _
      rw [map_sub]
      have h1 : algebraMap C E (algebraMap B C α) = algebraMap L E (α : L) :=
        (IsScalarTower.algebraMap_apply B L E α).symm
      have h2 : algebraMap C E (sigmaB σ α) = σ (algebraMap L E (α : L)) := sigmaB_coe σ α
      rw [h1, h2]
    have hc_mem : c ∈ diffGenIdeal K L E σ := by
      apply Ideal.subset_span
      exact ⟨α, hc_coe⟩
    rw [hbot, Ideal.mem_bot] at hc_mem
    apply hα_not
    have h0 : (c : E) = 0 := by rw [hc_mem]; rfl
    rw [hc_coe, sub_eq_zero] at h0
    exact h0.symm
  have hRHS_ne : (∏ σ ∈ S, diffGenIdeal K L E σ) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun σ hσ => hJ_ne σ hσ
  refine ideal_eq_of_forall_count hLHS_ne hRHS_ne fun v => ?_
  rw [count_finset_prod_ideal v S (diffGenIdeal K L E) hJ_ne]
  let 𝔮 : Ideal B := Ideal.comap (algebraMap B C) v.asIdeal
  have h𝔮_prime : 𝔮.IsPrime := v.isPrime.comap _
  have h𝔮_ne : 𝔮 ≠ ⊥ := comap_ne_bot_of_isIntegral v.ne_bot
  obtain ⟨x, h, _, hh0, hx_eval, hx_nsq, _, hx_gen, hx_other, hx_not_fix, hx_top⟩ :=
    exists_local_gen K L E S hS_not_mem hS_rep 𝔮 h𝔮_prime h𝔮_ne
  obtain ⟨s, hs_adjoin, hs_cond, hs_not_q⟩ :=
    conductor_not_mem_of_local_gen K L 𝔮 h𝔮_prime h𝔮_ne x h hh0 hx_eval hx_nsq hx_gen hx_other
  let xC : C := algebraMap B C x
  let sC : C := algebraMap B C s
  have hsC_not_v : sC ∉ v.asIdeal := hs_not_q
  have hs0 : s ≠ 0 := fun h0 => hs_not_q (by rw [h0]; exact zero_mem _)
  have hsC0 : sC ≠ 0 := fun h0 => hs0 (FaithfulSMul.algebraMap_injective B C (by
    dsimp only [sC] at h0
    rw [h0, map_zero]))
  have hsC_ne : Ideal.span {sC} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hsC0
  have hsC_count : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {sC})).factors = 0 :=
    count_eq_zero_of_not_le v hsC_ne (fun hle => hsC_not_v (hle (Ideal.subset_span rfl)))
  have hx_alg : Algebra.adjoin K {(algebraMap B L x)} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun u hu => by
        rcases Set.mem_singleton_iff.mp hu with rfl
        exact (Algebra.IsIntegral.isIntegral (algebraMap B L x)).isAlgebraic), hx_top]
    rfl
  have hcond_diff : conductor A x * differentIdeal A B =
      Ideal.span {Polynomial.aeval x (minpoly A x).derivative} :=
    conductor_mul_differentIdeal A K L x hx_alg
  have hcond_map_ne : Ideal.map (algebraMap B C) (conductor A x) ≠ ⊥ := by
    intro hbot
    apply hsC0
    rw [← Ideal.mem_bot, ← hbot]
    exact Ideal.mem_map_of_mem _ hs_cond
  have hcond_count : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.map (algebraMap B C) (conductor A x))).factors = 0 :=
    count_eq_zero_of_not_le v hcond_map_ne fun hle =>
      hsC_not_v (hle (Ideal.mem_map_of_mem _ hs_cond))
  have hfact := minpoly_factorization K L E S hS_not_mem hS_rep x hx_not_fix hx_top
  have hspan_prod_eq : ∀ (T : Finset (E ≃ₐ[K] E)) (g : (E ≃ₐ[K] E) → C),
      Ideal.span {∏ σ ∈ T, g σ} = ∏ σ ∈ T, Ideal.span {g σ} := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← Ideal.span_singleton_mul_span_singleton, ih]
  have hspan_prod : Ideal.map (algebraMap B C) (Ideal.span {Polynomial.aeval x (minpoly A x).derivative}) =
      ∏ σ ∈ S, Ideal.span {xC - sigmaB σ x} := by
    rw [Ideal.map_span, Set.image_singleton, hfact]
    exact hspan_prod_eq S (fun σ => xC - sigmaB σ x)
  have hspan_ne : ∀ σ ∈ S, Ideal.span {xC - sigmaB σ x} ≠ ⊥ := by
    intro σ hσS
    rw [Ne, Ideal.span_singleton_eq_bot, sub_eq_zero]
    intro heq
    apply hx_not_fix σ hσS
    have h0 := congrArg (fun z : C => (z : E)) heq
    have h1 : (xC : E) = algebraMap L E (x : L) := IsScalarTower.algebraMap_apply B L E x
    rw [h1, sigmaB_coe] at h0
    exact h0.symm
  have hLHS_count : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.map (algebraMap B C) (differentIdeal A B))).factors =
      ∑ σ ∈ S, (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {xC - sigmaB σ x})).factors := by
    have hmap_eq : Ideal.map (algebraMap B C) (conductor A x) * Ideal.map (algebraMap B C) (differentIdeal A B) =
        ∏ σ ∈ S, Ideal.span {xC - sigmaB σ x} := by
      rw [← Ideal.map_mul, hcond_diff, hspan_prod]
    have hc := congrArg (fun I : Ideal C => (Associates.mk v.asIdeal).count (Associates.mk I).factors) hmap_eq
    rw [count_mul_ideal v hcond_map_ne hLHS_ne, hcond_count, zero_add,
      count_finset_prod_ideal v S (fun σ => Ideal.span {xC - sigmaB σ x}) hspan_ne] at hc
    exact hc
  rw [hLHS_count]
  refine Finset.sum_congr rfl fun σ hσS => ?_
  have hspan_le_J : Ideal.span {xC - sigmaB σ x} ≤ diffGenIdeal K L E σ := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    apply Ideal.subset_span
    refine ⟨x, ?_⟩
    change algebraMap C E (xC - sigmaB σ x) = _
    rw [map_sub]
    have h1 : algebraMap C E xC = algebraMap L E (x : L) :=
      (IsScalarTower.algebraMap_apply B L E x).symm
    have h2 : algebraMap C E (sigmaB σ x) = σ (algebraMap L E (x : L)) := sigmaB_coe σ x
    rw [h1, h2]
  have hle1 : (Associates.mk v.asIdeal).count (Associates.mk (diffGenIdeal K L E σ)).factors ≤
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {xC - sigmaB σ x})).factors :=
    count_le_of_le v (hspan_ne σ hσS) (hJ_ne σ hσS) hspan_le_J
  have hmul_le : Ideal.span {sC} * diffGenIdeal K L E σ ≤ Ideal.span {xC - sigmaB σ x} := by
    dsimp only [diffGenIdeal]
    rw [Ideal.span_mul_span', Ideal.span_le]
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨a, ha, c, hc, rfl⟩
    rcases Set.mem_singleton_iff.mp ha with rfl
    rcases hc with ⟨b, hb⟩
    have hc_eq : c = algebraMap B C b - sigmaB σ b := by
      apply FaithfulSMul.algebraMap_injective C E
      change (c : E) = algebraMap C E (algebraMap B C b - sigmaB σ b)
      rw [hb, map_sub]
      have h1 : algebraMap C E (algebraMap B C b) = algebraMap L E (b : L) :=
        (IsScalarTower.algebraMap_apply B L E b).symm
      have h2 : algebraMap C E (sigmaB σ b) = σ (algebraMap L E (b : L)) := sigmaB_coe σ b
      rw [h1, h2]
    rw [hc_eq]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs_adjoin
    obtain ⟨Q, hQ⟩ := hs_adjoin
    have hsb_mem : s * b ∈ Algebra.adjoin A ({x} : Set B) :=
      (mem_conductor_iff.mp hs_cond) b
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hsb_mem
    obtain ⟨P, hP⟩ := hsb_mem
    let PC : Polynomial C := P.map (algebraMap A C)
    let QC : Polynomial C := Q.map (algebraMap A C)
    have hsC_eval : sC = QC.eval xC := by
      dsimp only [sC, QC, xC]
      rw [← hQ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.eval_map,
        Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun r => (IsScalarTower.algebraMap_apply A B C r).symm
    have hsbC_eval : sC * algebraMap B C b = PC.eval xC := by
      dsimp only [sC, PC, xC]
      rw [← map_mul, ← hP, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.eval_map,
        Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun r => (IsScalarTower.algebraMap_apply A B C r).symm
    have hs_sig : sigmaB σ s = QC.eval (sigmaB σ x) := by
      dsimp only [QC]
      rw [← hQ]
      exact sigmaB_aeval σ Q x
    have hsb_sig : sigmaB σ s * sigmaB σ b = PC.eval (sigmaB σ x) := by
      rw [← sigmaB_mul, ← hP]
      exact sigmaB_aeval σ P x
    have hident : sC * (algebraMap B C b - sigmaB σ b) =
        (PC.eval xC - PC.eval (sigmaB σ x)) - (QC.eval xC - QC.eval (sigmaB σ x)) * sigmaB σ b := by
      rw [← hsC_eval, ← hsbC_eval, ← hs_sig, ← hsb_sig]
      ring
    rw [hident]
    have h1 : PC.eval xC - PC.eval (sigmaB σ x) ∈ Ideal.span {xC - sigmaB σ x} := by
      obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub xC (sigmaB σ x) PC
      rw [ht]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have h2 : (QC.eval xC - QC.eval (sigmaB σ x)) * sigmaB σ b ∈ Ideal.span {xC - sigmaB σ x} := by
      obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub xC (sigmaB σ x) QC
      rw [ht]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    exact (Ideal.span {xC - sigmaB σ x}).sub_mem h1 h2
  have hle2 : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {xC - sigmaB σ x})).factors ≤
      (Associates.mk v.asIdeal).count (Associates.mk (diffGenIdeal K L E σ)).factors := by
    have hprod_ne : Ideal.span {sC} * diffGenIdeal K L E σ ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot]
      exact mul_ne_zero hsC_ne (hJ_ne σ hσS)
    have hc := count_le_of_le v hprod_ne (hspan_ne σ hσS) hmul_le
    rw [count_mul_ideal v hsC_ne (hJ_ne σ hσS), hsC_count, zero_add] at hc
    exact hc
  exact le_antisymm hle2 hle1

end OMA.P_mo_97708

theorem OMA.solution : type_of% @OMA.S_mo_97708.main := by
  exact OMA.P_mo_97708.solution_aux

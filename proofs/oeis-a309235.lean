import OMAStatements.S_oeis_a309235

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a309235

private lemma rat_den_dvd_iff (q : ℚ) (m : ℕ) :
    q.den ∣ m ↔ ∃ z : ℤ, (m : ℚ) * q = (z : ℚ) := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ) * q.num, ?_⟩
    push_cast
    rw [mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
  · rintro ⟨z, hz⟩
    have hmul : (((m : ℤ) * q.num : ℤ) : ℚ) = ((z * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc
        (m : ℚ) * (q.num : ℚ) = (m : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℚ) * q) * (q.den : ℚ) := by ring
        _ = (z : ℚ) * (q.den : ℚ) := by rw [hz]
    have hint : (m : ℤ) * q.num = z * (q.den : ℤ) := Int.cast_injective hmul
    have hnat : m * q.num.natAbs = z.natAbs * q.den := by
      have := congrArg Int.natAbs hint
      simpa [Int.natAbs_mul] using this
    have hdvd : q.den ∣ m * q.num.natAbs := ⟨z.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

private lemma A309132_dvd_iff (m : ℕ) (hm : 1 ≤ m) :
    A309132 m ∣ m ↔ m ∣ (bernoulli (m - 1)).den := by
  unfold A309132
  rw [rat_den_dvd_iff]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (m : ℚ) * bernoulliFrac m =
      ((bernoulli (m - 1)).num : ℚ) + ((bernoulli (m - 1)).den : ℚ) / (m : ℚ) := by
    unfold bernoulliFrac
    field_simp [hm0]
  rw [hmul]
  constructor
  · rintro ⟨z, hz⟩
    have hdiv : ((bernoulli (m - 1)).den : ℚ) / (m : ℚ) =
        ((z - (bernoulli (m - 1)).num : ℤ) : ℚ) := by
      push_cast
      linarith
    have hq : (((bernoulli (m - 1)).den : ℤ) : ℚ) =
        (((m : ℤ) * (z - (bernoulli (m - 1)).num) : ℤ) : ℚ) := by
      have h1 := congrArg (· * (m : ℚ)) hdiv
      field_simp [hm0] at h1
      push_cast at h1 ⊢
      linarith
    have hint : ((bernoulli (m - 1)).den : ℤ) = (m : ℤ) * (z - (bernoulli (m - 1)).num) :=
      Int.cast_injective hq
    exact Int.natCast_dvd_natCast.mp ⟨z - (bernoulli (m - 1)).num, hint⟩
  · rintro ⟨k, hk⟩
    refine ⟨(bernoulli (m - 1)).num + (k : ℤ), ?_⟩
    have hk' : ((bernoulli (m - 1)).den : ℚ) = (m : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hk']
    push_cast
    field_simp [hm0]

private lemma rat_den_eq_of_coprime {q : ℚ} {N : ℤ} {D : ℕ}
    (hEq : (D : ℚ) * q = (N : ℚ)) (hCop : N.natAbs.Coprime D) : q.den = D := by
  have h1 : q.den ∣ D := (rat_den_dvd_iff q D).mpr ⟨N, hEq⟩
  have hmul : (((D : ℤ) * q.num : ℤ) : ℚ) = ((N * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc
      (D : ℚ) * (q.num : ℚ) = (D : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((D : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (N : ℚ) * (q.den : ℚ) := by rw [hEq]
  have hint : (D : ℤ) * q.num = N * (q.den : ℤ) := Int.cast_injective hmul
  have hnat : D * q.num.natAbs = N.natAbs * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  have h2 : D ∣ q.den := hCop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm h1 h2

private lemma bernoulli_even_den (k : ℕ) :
    (bernoulli (2 * k)).den =
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k), p := by
  set S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  set D := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  have hB : bernoulli (2 * k) = (z : ℚ) - ∑ p ∈ S, (1 : ℚ) / p := by
    linarith [hz]
  let N : ℤ := (D : ℤ) * z - ∑ p ∈ S, ((∏ q ∈ S.erase p, q : ℕ) : ℤ)
  have hEq : (D : ℚ) * bernoulli (2 * k) = (N : ℚ) := by
    rw [hB, mul_sub, Finset.mul_sum]
    simp only [N, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero
    have hD_eq : D = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hp).symm
    have hD_q : (D : ℚ) = (p : ℚ) * ((∏ q ∈ S.erase p, q : ℕ) : ℚ) := by exact_mod_cast hD_eq
    rw [hD_q]
    field_simp [hp0]
  have hCop : N.natAbs.Coprime D := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpp : p.Prime := hS_prime p hp
    rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
    intro hdvd
    have hzdvd : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hdvd
    have hpD : (p : ℤ) ∣ (D : ℤ) * z :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem id hp)) z
    have hsum_dvd : (p : ℤ) ∣ ∑ q ∈ S, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) := by
      have hsub := dvd_sub hpD hzdvd
      simpa [N] using hsub
    rw [← Finset.add_sum_erase _ _ hp] at hsum_dvd
    have hrest : (p : ℤ) ∣ ∑ q ∈ S.erase p, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) := by
      refine Finset.dvd_sum fun q hq => ?_
      have hpq : p ∈ S.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hp⟩
      exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem id hpq)
    have hself_z : (p : ℤ) ∣ ((∏ r ∈ S.erase p, r : ℕ) : ℤ) := by
      have := dvd_sub hsum_dvd hrest
      simpa using this
    have hself : p ∣ ∏ r ∈ S.erase p, r := Int.natCast_dvd_natCast.mp hself_z
    obtain ⟨r, hr, hpr⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hself
    have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
    have hr_prime : r.Prime := hS_prime r (Finset.mem_erase.mp hr).2
    exact hrp ((Nat.prime_dvd_prime_iff_eq hpp hr_prime).mp hpr).symm
  exact rat_den_eq_of_coprime hEq hCop

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  intro x hx
  by_contra hnu
  have hx1 : x ≠ 1 := fun h => hnu (h ▸ isUnit_one)
  obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd hx1
  have hqq : q * q ∣ ∏ p ∈ S, p := (mul_dvd_mul hqx hqx).trans hx
  have hq_dvd : q ∣ ∏ p ∈ S, p := (dvd_mul_right q q).trans hqq
  obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_dvd
  have hq_mem : q ∈ S := by
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp]
  rw [← Finset.mul_prod_erase S (fun p => p) hq_mem] at hqq
  have hq_rest : q ∣ ∏ r ∈ S.erase q, r := (Nat.mul_dvd_mul_iff_left hq.pos).mp hqq
  obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_rest
  have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
  have hr_prime : r.Prime := hS r (Finset.mem_erase.mp hr).2
  exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hqr).symm

private lemma prod_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have hne : m ≠ 0 := hm.ne_zero
  calc
    ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpos : 1 ≤ m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
      have hle : m.factorization p ≤ 1 := by
        by_contra hlt
        have h2 : 2 ≤ m.factorization p := by omega
        have hdvd : p ^ 2 ∣ m :=
          (pow_dvd_pow p h2).trans (Nat.ordProj_dvd m p)
        have hunit : IsUnit p := hm p (by simpa [sq] using hdvd)
        exact hpp.ne_one (Nat.isUnit_iff.mp hunit)
      have heq : m.factorization p = 1 := le_antisymm hle hpos
      rw [heq, pow_one]
    _ = m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hne

private lemma dvd_prod_primes_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    m ∣ ∏ p ∈ S, p ↔ Squarefree m ∧ ∀ p, p.Prime → p ∣ m → p ∈ S := by
  constructor
  · intro hdvd
    refine ⟨(squarefree_prod_primes S hS).squarefree_of_dvd hdvd, fun p hp hpm => ?_⟩
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpm.trans hdvd)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hpq]
  · rintro ⟨hsq, hmem⟩
    have hsub : m.primeFactors ⊆ S := fun p hp =>
      hmem p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [← prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

private lemma prod_dvd_of_pairwise_coprime {S : Finset ℕ} {n : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hdvd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hacop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    exact hacop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp q hq => hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma korselt_iff {m : ℕ} (hm : 2 ≤ m) :
    (∀ a : ℕ, a ^ m ≡ a [MOD m]) ↔
      Squarefree m ∧ ∀ p, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) := by
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro x hx
      by_contra hnu
      have hx1 : x ≠ 1 := fun h => hnu (h ▸ isUnit_one)
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
      have hdvd : p * p ∣ m := (mul_dvd_mul hpx hpx).trans hx
      have hmod : p ^ m ≡ p [MOD p * p] := (hall p).of_dvd hdvd
      have hpow : p * p ∣ p ^ m := by
        rw [← sq]
        exact pow_dvd_pow p hm
      have h0 : 0 ≡ p [MOD p * p] := (Nat.modEq_zero_iff_dvd.mpr hpow).symm.trans hmod
      have hpp : p * p ∣ p := Nat.modEq_zero_iff_dvd.mp h0.symm
      have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hpp
      have := hp.two_le
      nlinarith
    · intro p hp hpm
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      set a : ℕ := (g : ZMod p).val
      have ha : (a : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
      have hmod : a ^ m ≡ a [MOD p] := (hall a).of_dvd hpm
      have hz : (g : ZMod p) ^ m = (g : ZMod p) := by
        have hcast := (ZMod.natCast_eq_natCast_iff (a ^ m) a p).mpr hmod
        simpa [ha] using hcast
      have hpow : g ^ (m - 1) = 1 := by
        have h1 : g ^ (m - 1) * g = 1 * g := by
          apply Units.ext
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, one_mul]
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), hz]
        exact mul_right_cancel h1
      have hord : orderOf g ∣ m - 1 := orderOf_dvd_of_pow_eq_one hpow
      rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units] at hord
  · rintro ⟨hsq, hdiv⟩ a
    have hle : a ≤ a ^ m := Nat.le_self_pow (by omega) a
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hle]
    suffices (∏ p ∈ m.primeFactors, p) ∣ a ^ m - a by
      rwa [prod_primeFactors_of_squarefree hsq] at this
    refine prod_dvd_of_pairwise_coprime ?_ ?_
    · intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hpp⟩
      rw [← Nat.modEq_iff_dvd' hle, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      by_cases ha : (a : ZMod p) = 0
      · rw [ha, zero_pow (by omega)]
      · obtain ⟨c, hc⟩ := hdiv p hpp hpm
        have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
        calc
          (a : ZMod p) ^ m = (a : ZMod p) ^ (m - 1 + 1) := by
            rw [Nat.sub_add_cancel (by omega)]
          _ = (a : ZMod p) ^ (m - 1) * (a : ZMod p) := pow_succ _ _
          _ = ((a : ZMod p) ^ (p - 1)) ^ c * (a : ZMod p) := by rw [hc, pow_mul]
          _ = (a : ZMod p) := by rw [hfermat, one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a309235.main := by
  intro m hm hnp
  rw [A309132_dvd_iff m (by omega)]
  rcases Nat.even_or_odd m with heven | ⟨k, hk⟩
  · have hm4 : 4 ≤ m := by
      obtain ⟨r, rfl⟩ := heven
      have hr : r ≠ 1 := by rintro rfl; exact hnp Nat.prime_two
      omega
    have hodd : Odd (m - 1) := by
      obtain ⟨r, rfl⟩ := heven
      exact ⟨r - 1, by omega⟩
    have hB : bernoulli (m - 1) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
    have hL : ¬ m ∣ (bernoulli (m - 1)).den := by
      rw [hB]
      simp only [Rat.den_zero, Nat.dvd_one]
      omega
    have hR : ¬ IsCarmichael m := by
      rintro ⟨_, _, hall⟩
      have hmod := hall (m - 1)
      have hz := (ZMod.natCast_eq_natCast_iff ((m - 1) ^ m) (m - 1) m).mpr hmod
      have hm1 : ((m - 1 : ℕ) : ZMod m) = -1 := by
        have hadd : ((m - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left (by simpa using hadd)
      rw [Nat.cast_pow, hm1, heven.neg_one_pow] at hz
      have h2 : ((2 : ℕ) : ZMod m) = 0 := by
        have h11 : (1 : ZMod m) + 1 = 0 := by
          calc (1 : ZMod m) + 1 = 1 + (-1) := by rw [← hz]
            _ = 0 := add_neg_cancel 1
        simpa [one_add_one_eq_two] using h11
      have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
      have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact iff_of_false hL hR
  · have hk_pos : 1 ≤ k := by omega
    have hm1 : m - 1 = 2 * k := by omega
    rw [hm1, bernoulli_even_den k]
    rw [dvd_prod_primes_iff _ (fun p hp => (Finset.mem_filter.mp hp).2.1)]
    simp only [IsCarmichael, hm, hnp, not_false_eq_true, true_and]
    rw [korselt_iff hm, hm1]
    refine and_congr_right fun _ => forall_congr' fun p =>
      imp_congr_right fun hp => imp_congr_right fun _ => ?_
    simp only [Finset.mem_filter, Finset.mem_range, hp, true_and, and_iff_right_iff_imp]
    intro hdvd
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
    omega

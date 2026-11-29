import OMAStatements.S_oeis_a389079

/-!
# Proof of OEIS A389079 conjecture

We prove that every odd nonsquarefree `k` satisfying `2 * k ≤ usigma(k) + sqfree_sigma(k)` has
at least three distinct prime factors and cannot have Euler form `p ^ (1 + 4 * j) * r ^ 2` with
`p ≡ 1 (mod 4)` prime, `r > 1`, and `gcd p r = 1`.
-/

namespace OeisA389079Proof

open scoped BigOperators

private lemma prod_primeFactors_pow {k : ℕ} (hk : k ≠ 0) :
    ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk

private lemma factorization_pos_of_mem_primeFactors {k p : ℕ} (hp : p ∈ k.primeFactors) :
    1 ≤ k.factorization p := by
  have hsupp : p ∈ k.factorization.support := by
    rw [Nat.support_factorization]
    exact hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)

private lemma coprime_prod_disjoint {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ q ∈ T, q.Prime) (hdisj : Disjoint S T) (e : ℕ → ℕ) :
    Nat.Coprime (∏ p ∈ S, p ^ e p) (∏ q ∈ T, q ^ e q) := by
  refine Nat.Coprime.prod_left fun p hp => ?_
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
  exact ((Nat.coprime_primes (hS p hp) (hT q hq)).mpr hpq).pow (e p) (e q)

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    intro x hxx
    have hnx : ¬ (p ∣ x) := by
      intro hpx
      have hpp : p * p ∣ p * ∏ q ∈ s, q := dvd_trans (mul_dvd_mul hpx hpx) hxx
      have hpb : p ∣ ∏ q ∈ s, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpb)
    have hcopx : Nat.Coprime p x := hp.coprime_iff_not_dvd.mpr hnx
    have hxb : x * x ∣ ∏ q ∈ s, q := (hcopx.mul_right hcopx).symm.dvd_of_dvd_mul_left hxx
    exact ih hs x hxb

private lemma primeFactors_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {e : ℕ → ℕ} (he : ∀ p ∈ S, 1 ≤ e p) :
    (∏ p ∈ S, p ^ e p).primeFactors = S := by
  have hprod_ne : ∏ p ∈ S, p ^ e p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
    obtain ⟨q, hqS, hpdvd⟩ := hdvd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp (hp.dvd_of_dvd_pow hpdvd)
    exact hpq ▸ hqS
  · intro hpS
    refine ⟨hS p hpS, ?_, hprod_ne⟩
    exact dvd_trans (dvd_pow_self p (Nat.ne_of_gt (he p hpS))) (Finset.dvd_prod_of_mem _ hpS)

private lemma sum_unitaryDivisors {k : ℕ} (hk : k ≠ 0) :
    ∑ d ∈ OMA.S_oeis_a389079.unitaryDivisors k, d =
      ∏ p ∈ k.primeFactors, (1 + p ^ k.factorization p) := by
  rw [Finset.prod_one_add]
  refine (Finset.sum_nbij' (fun S => ∏ p ∈ S, p ^ k.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hP : ∀ p ∈ k.primeFactors, p.Prime := fun p hp => (Nat.prime_of_mem_primeFactors hp)
    have hSe : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS hp)
    have hTe : ∀ q ∈ k.primeFactors \ S, q.Prime :=
      fun q hq => hP q (Finset.sdiff_subset hq)
    have hmul :
        (∏ p ∈ S, p ^ k.factorization p) * (∏ q ∈ k.primeFactors \ S, q ^ k.factorization q) = k := by
      rw [mul_comm, Finset.prod_sdiff hS, prod_primeFactors_pow hk]
    have hpos : 0 < ∏ p ∈ S, p ^ k.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (hSe p hp).pos _
    rw [OMA.S_oeis_a389079.unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨_, hmul.symm⟩, hk⟩, ?_⟩
    have hdiv : k / (∏ p ∈ S, p ^ k.factorization p) =
        ∏ q ∈ k.primeFactors \ S, q ^ k.factorization q := by
      calc
        k / (∏ p ∈ S, p ^ k.factorization p)
            = ((∏ p ∈ S, p ^ k.factorization p) *
                (∏ q ∈ k.primeFactors \ S, q ^ k.factorization q)) /
                (∏ p ∈ S, p ^ k.factorization p) := by rw [hmul]
        _ = ∏ q ∈ k.primeFactors \ S, q ^ k.factorization q := Nat.mul_div_right _ hpos
    rw [hdiv]
    exact coprime_prod_disjoint hSe hTe disjoint_sdiff_self_right _
  · intro d hd
    rw [OMA.S_oeis_a389079.unitaryDivisors, Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hk
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact primeFactors_prod_prime_pow (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))
      (fun p hp => factorization_pos_of_mem_primeFactors (hS hp))
  · intro d hd
    rw [OMA.S_oeis_a389079.unitaryDivisors, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hk hdvd
    have hq0 : k / d ≠ 0 := by
      intro hz
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
      rw [hz, mul_zero] at hmul
      exact hk hmul.symm
    have hprod_eq : ∏ p ∈ d.primeFactors, p ^ k.factorization p =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.mem_primeFactors] at hp
      have hnotdvd : ¬ (p ∣ k / d) := fun h =>
        hp.1.not_dvd_one (hcop ▸ Nat.dvd_gcd hp.2.1 h)
      have hfac : k.factorization p = d.factorization p + (k / d).factorization p := by
        have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
        nth_rw 1 [← hmul]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.coe_add, Pi.add_apply]
      have hzf : (k / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotdvd
      rw [hfac, hzf, add_zero]
    rw [hprod_eq, prod_primeFactors_pow hd0]

private lemma sum_squarefree_divisors {k : ℕ} (hk : k ≠ 0) :
    ∑ d ∈ k.divisors.filter Squarefree, d = ∏ p ∈ k.primeFactors, (1 + p) := by
  rw [Finset.prod_one_add]
  refine (Finset.sum_nbij' (fun S => ∏ p ∈ S, p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hSq : Squarefree (∏ p ∈ S, p) :=
      squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
    have hdvd1 : (∏ p ∈ S, p) ∣ ∏ p ∈ k.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset S k.primeFactors (fun x => x) hS
    have hdvd2 : (∏ p ∈ k.primeFactors, p) ∣ ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ k.factorization p := factorization_pos_of_mem_primeFactors hp
      exact dvd_pow_self p (Nat.ne_of_gt hpos)
    rw [prod_primeFactors_pow hk] at hdvd2
    exact ⟨⟨dvd_trans hdvd1 hdvd2, hk⟩, hSq⟩
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hk
  · intro S hS
    rw [Finset.mem_powerset] at hS
    simpa using primeFactors_prod_prime_pow
      (fun p hp => Nat.prime_of_mem_primeFactors (hS hp)) (fun _ _ => le_rfl)
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hsq⟩
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hk hdvd
    have hprod_eq : ∏ p ∈ d.primeFactors, p = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.mem_primeFactors] at hp
      have hle1 : d.factorization p ≤ 1 := by
        by_contra hlt
        have h2 : 2 ≤ d.factorization p := by omega
        have hpp : p * p ∣ d := by
          rw [← sq]
          exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd d p)
        exact hp.1.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hge1 : 1 ≤ d.factorization p :=
        factorization_pos_of_mem_primeFactors ((Nat.mem_primeFactors).mpr hp)
      have h1 : d.factorization p = 1 := le_antisymm hle1 hge1
      rw [h1, pow_one]
    rw [hprod_eq, prod_primeFactors_pow hd0]

private lemma rat_ineq_of_inSeq {k : ℕ} (hk : OMA.S_oeis_a389079.InSeq k) :
    (2 : ℚ) ≤
      (∏ p ∈ k.primeFactors, (1 + 1 / (p : ℚ) ^ k.factorization p)) +
      (∏ p ∈ k.primeFactors, ((1 + (p : ℚ)) / (p : ℚ) ^ k.factorization p)) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk.1 (by decide)
  have hkq_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hprod_k : (k : ℚ) = ∏ p ∈ k.primeFactors, (p : ℚ) ^ k.factorization p := by
    have h := congrArg (Nat.cast (R := ℚ)) (prod_primeFactors_pow hk0)
    push_cast at h
    exact h.symm
  have hu : (∑ d ∈ OMA.S_oeis_a389079.unitaryDivisors k, (d : ℚ)) / (k : ℚ) =
      ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℚ) ^ k.factorization p) := by
    have huN := congrArg (Nat.cast (R := ℚ)) (sum_unitaryDivisors hk0)
    push_cast at huN
    rw [huN, hprod_k, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpe0 : (p : ℚ) ^ k.factorization p ≠ 0 := pow_ne_zero _ hp0
    field_simp [hpe0]
    ring
  have hs : (∑ d ∈ k.divisors.filter Squarefree, (d : ℚ)) / (k : ℚ) =
      ∏ p ∈ k.primeFactors, ((1 + (p : ℚ)) / (p : ℚ) ^ k.factorization p) := by
    have hsN := congrArg (Nat.cast (R := ℚ)) (sum_squarefree_divisors hk0)
    push_cast at hsN
    rw [hsN, hprod_k, ← Finset.prod_div_distrib]
  rw [← hu, ← hs, ← add_div]
  rw [le_div_iff₀ hkq_pos]
  have hN : ((2 * k : ℕ) : ℚ) ≤
      ((∑ d ∈ OMA.S_oeis_a389079.unitaryDivisors k, d) +
        ∑ d ∈ k.divisors.filter Squarefree, d : ℕ) := by exact_mod_cast hk.2.2
  push_cast at hN
  exact hN

private lemma unit_factor_le {x₀ x : ℚ} (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) {e₀ e : ℕ} (he : e₀ ≤ e) :
    1 + 1 / x ^ e ≤ 1 + 1 / x₀ ^ e₀ := by
  have h1 : (0 : ℚ) < x₀ ^ e₀ := pow_pos (lt_of_lt_of_le zero_lt_one hx₀) _
  have h2 : x₀ ^ e₀ ≤ x ^ e₀ := pow_le_pow_left₀ (le_trans zero_le_one hx₀) hx e₀
  have h3 : x ^ e₀ ≤ x ^ e := pow_le_pow_right₀ (le_trans hx₀ hx) he
  have hpow : x₀ ^ e₀ ≤ x ^ e := le_trans h2 h3
  have hdiv : 1 / x ^ e ≤ 1 / x₀ ^ e₀ := one_div_le_one_div_of_le h1 hpow
  linarith

private lemma sqfree_factor_le {x₀ x : ℚ} (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) {e₀ e : ℕ}
    (he₀ : 1 ≤ e₀) (he : e₀ ≤ e) :
    (1 + x) / x ^ e ≤ (1 + x₀) / x₀ ^ e₀ := by
  have hx0_pos : (0 : ℚ) < x₀ := lt_of_lt_of_le zero_lt_one hx₀
  have hx_pos : (0 : ℚ) < x := lt_of_lt_of_le hx0_pos hx
  have hpow_step : (1 + x) / x ^ e ≤ (1 + x) / x ^ e₀ := by
    refine div_le_div_of_nonneg_left (by positivity) (pow_pos hx_pos _) ?_
    exact pow_le_pow_right₀ (le_trans hx₀ hx) he
  have h1 : (1 + x) / x ^ e₀ ≤ (1 + x₀) / x₀ ^ e₀ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he₀
    rw [pow_add, pow_one, pow_add, pow_one]
    have hnum : (1 + x) / x ≤ (1 + x₀) / x₀ := by
      rw [div_le_div_iff₀ hx_pos hx0_pos]
      nlinarith
    have hden : x₀ ^ m ≤ x ^ m := pow_le_pow_left₀ hx0_pos.le hx m
    have hden_pos : (0 : ℚ) < x₀ ^ m := pow_pos hx0_pos m
    have hx_den_pos : (0 : ℚ) < x ^ m := pow_pos hx_pos m
    calc
      (1 + x) / (x ^ m * x) = ((1 + x) / x) / x ^ m := by
        rw [div_div, mul_comm]
      _ ≤ ((1 + x₀) / x₀) / x ^ m := div_le_div_of_nonneg_right hnum hx_den_pos.le
      _ ≤ ((1 + x₀) / x₀) / x₀ ^ m := div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (1 + x₀) / (x₀ ^ m * x₀) := by rw [div_div, mul_comm]
  exact le_trans hpow_step h1

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  have hmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private lemma exists_sq_factor_of_not_squarefree {k : ℕ} (hk0 : k ≠ 0) (hnsq : ¬ Squarefree k) :
    ∃ p ∈ k.primeFactors, 2 ≤ k.factorization p := by
  by_contra h
  push Not at h
  have hk_eq : k = ∏ p ∈ k.primeFactors, p := by
    nth_rw 1 [← prod_primeFactors_pow hk0]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hle1 : k.factorization p ≤ 1 := Nat.lt_succ_iff.mp (h p hp)
    have hge1 : 1 ≤ k.factorization p := factorization_pos_of_mem_primeFactors hp
    rw [le_antisymm hle1 hge1, pow_one]
  exact hnsq (hk_eq ▸ squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma three_le_card_primeFactors {k : ℕ} (hk : OMA.S_oeis_a389079.InSeq k) :
    3 ≤ k.primeFactors.card := by
  by_contra hcard
  have hlt3 : k.primeFactors.card < 3 := Nat.lt_of_not_ge hcard
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk.1 (by decide)
  obtain ⟨p₀, hp₀_mem, hp₀_ge2⟩ := exists_sq_factor_of_not_squarefree hk0 hk.2.1
  have hcard_pos : 1 ≤ k.primeFactors.card := Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
  have hcases : k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp₀_eq : p₀ = p := by
      have : p₀ ∈ ({p} : Finset ℕ) := hp_eq ▸ hp₀_mem
      simpa using this
    have hp_mem : p ∈ k.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := hk.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
    have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
    have he2 : 2 ≤ k.factorization p := hp₀_eq ▸ hp₀_ge2
    have hprod_k : p ^ k.factorization p = k := by
      have := prod_primeFactors_pow hk0
      rwa [hp_eq, Finset.prod_singleton] at this
    have hu : ∑ d ∈ OMA.S_oeis_a389079.unitaryDivisors k, d = 1 + p ^ k.factorization p := by
      have := sum_unitaryDivisors hk0
      rwa [hp_eq, Finset.prod_singleton] at this
    have hs : ∑ d ∈ k.divisors.filter Squarefree, d = 1 + p := by
      have := sum_squarefree_divisors hk0
      rwa [hp_eq, Finset.prod_singleton] at this
    have hineq : 2 * p ^ k.factorization p ≤ (1 + p ^ k.factorization p) + (1 + p) := by
      have hk22 := hk.2.2
      rw [hu, hs] at hk22
      calc
        2 * p ^ k.factorization p = 2 * k := by rw [hprod_k]
        _ ≤ (1 + p ^ k.factorization p) + (1 + p) := hk22
    have hpow2 : p ^ 2 ≤ p ^ k.factorization p := Nat.pow_le_pow_right hp.pos he2
    have h3p : 3 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp3
    omega
  · obtain ⟨p, q, hpq_ne, hpq_eq⟩ := Finset.card_eq_two.mp h2
    wlog hlt : p < q generalizing p q
    · have hgt : q < p := lt_of_le_of_ne (not_lt.mp hlt) hpq_ne.symm
      exact this q p hpq_ne.symm (by rw [Finset.pair_comm]; exact hpq_eq) hgt
    have hp_mem : p ∈ k.primeFactors := by rw [hpq_eq]; simp
    have hq_mem : q ∈ k.primeFactors := by rw [hpq_eq]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_odd : Odd p := hk.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
    have hq_odd : Odd q := hk.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
    have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
    have hq5 : 5 ≤ q := by
      have hqmod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
      omega
    have hep1 : 1 ≤ k.factorization p := factorization_pos_of_mem_primeFactors hp_mem
    have heq1 : 1 ≤ k.factorization q := factorization_pos_of_mem_primeFactors hq_mem
    have hrat := rat_ineq_of_inSeq hk
    rw [hpq_eq, Finset.prod_pair hpq_ne, Finset.prod_pair hpq_ne] at hrat
    have hp_q : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    have hq_q : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    have hcases_exp : 2 ≤ k.factorization p ∨ 2 ≤ k.factorization q := by
      have : p₀ ∈ ({p, q} : Finset ℕ) := hpq_eq ▸ hp₀_mem
      rcases Finset.mem_insert.mp this with hpl | hql
      · left; exact hpl ▸ hp₀_ge2
      · right; exact (Finset.mem_singleton.mp hql) ▸ hp₀_ge2
    rcases hcases_exp with hep2 | heq2
    · have hu1 : 1 + 1 / (p : ℚ) ^ k.factorization p ≤ 1 + 1 / (3 : ℚ) ^ 2 :=
        unit_factor_le (by norm_num) hp_q hep2
      have hu2 : 1 + 1 / (q : ℚ) ^ k.factorization q ≤ 1 + 1 / (5 : ℚ) ^ 1 :=
        unit_factor_le (by norm_num) hq_q heq1
      have hs1 : (1 + (p : ℚ)) / (p : ℚ) ^ k.factorization p ≤ (1 + 3) / (3 : ℚ) ^ 2 :=
        sqfree_factor_le (by norm_num) hp_q (by norm_num) hep2
      have hs2 : (1 + (q : ℚ)) / (q : ℚ) ^ k.factorization q ≤ (1 + 5) / (5 : ℚ) ^ 1 :=
        sqfree_factor_le (by norm_num) hq_q (by norm_num) heq1
      have hmul1 :
          (1 + 1 / (p : ℚ) ^ k.factorization p) * (1 + 1 / (q : ℚ) ^ k.factorization q) ≤
            (1 + 1 / (3 : ℚ) ^ 2) * (1 + 1 / (5 : ℚ) ^ 1) := by
        gcongr
      have hmul2 :
          ((1 + (p : ℚ)) / (p : ℚ) ^ k.factorization p) *
              ((1 + (q : ℚ)) / (q : ℚ) ^ k.factorization q) ≤
            ((1 + 3) / (3 : ℚ) ^ 2) * ((1 + 5) / (5 : ℚ) ^ 1) := by
        gcongr
      linarith [show (1 + 1 / (3 : ℚ) ^ 2) * (1 + 1 / (5 : ℚ) ^ 1) +
          ((1 + 3) / (3 : ℚ) ^ 2) * ((1 + 5) / (5 : ℚ) ^ 1) < 2 by norm_num]
    · have hu1 : 1 + 1 / (p : ℚ) ^ k.factorization p ≤ 1 + 1 / (3 : ℚ) ^ 1 :=
        unit_factor_le (by norm_num) hp_q hep1
      have hu2 : 1 + 1 / (q : ℚ) ^ k.factorization q ≤ 1 + 1 / (5 : ℚ) ^ 2 :=
        unit_factor_le (by norm_num) hq_q heq2
      have hs1 : (1 + (p : ℚ)) / (p : ℚ) ^ k.factorization p ≤ (1 + 3) / (3 : ℚ) ^ 1 :=
        sqfree_factor_le (by norm_num) hp_q (by norm_num) hep1
      have hs2 : (1 + (q : ℚ)) / (q : ℚ) ^ k.factorization q ≤ (1 + 5) / (5 : ℚ) ^ 2 :=
        sqfree_factor_le (by norm_num) hq_q (by norm_num) heq2
      have hmul1 :
          (1 + 1 / (p : ℚ) ^ k.factorization p) * (1 + 1 / (q : ℚ) ^ k.factorization q) ≤
            (1 + 1 / (3 : ℚ) ^ 1) * (1 + 1 / (5 : ℚ) ^ 2) := by
        gcongr
      have hmul2 :
          ((1 + (p : ℚ)) / (p : ℚ) ^ k.factorization p) *
              ((1 + (q : ℚ)) / (q : ℚ) ^ k.factorization q) ≤
            ((1 + 3) / (3 : ℚ) ^ 1) * ((1 + 5) / (5 : ℚ) ^ 2) := by
        gcongr
      linarith [show (1 + 1 / (3 : ℚ) ^ 1) * (1 + 1 / (5 : ℚ) ^ 2) +
          ((1 + 3) / (3 : ℚ) ^ 1) * ((1 + 5) / (5 : ℚ) ^ 2) < 2 by norm_num]

private def teleG (m : ℕ) : ℚ := (4 * (m : ℚ)) / (4 * (m : ℚ) - 1)

private lemma teleG_ge_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ teleG m := by
  have hm_q : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rw [teleG, le_div_iff₀ (by linarith)]
  linarith

private lemma tele_step {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (2 * (m : ℚ) + 1) ^ 2) * teleG (m + 1) ≤ teleG m := by
  have hm_q : (1 : ℚ) ≤ m := by exact_mod_cast hm
  simp only [teleG]
  push_cast
  have hd1 : (0 : ℚ) < (2 * (m : ℚ) + 1) ^ 2 := by positivity
  have hd2 : (0 : ℚ) < 4 * ((m : ℚ) + 1) - 1 := by linarith
  have hd3 : (0 : ℚ) < 4 * (m : ℚ) - 1 := by linarith
  have hlhs : 1 + 1 / (2 * (m : ℚ) + 1) ^ 2 = ((2 * (m : ℚ) + 1) ^ 2 + 1) / (2 * (m : ℚ) + 1) ^ 2 := by
    field_simp [hd1.ne']
  rw [hlhs, div_mul_div_comm, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
  nlinarith

private lemma prod_Ico_odd_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∏ m ∈ Finset.Ico 1 N, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2) ≤ 4 / 3 := by
  have hmain : (∏ m ∈ Finset.Ico 1 N, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2)) * teleG N ≤ teleG 1 := by
    induction N with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hN with h1 | hlt
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
      · have hn1 : 1 ≤ n := by omega
        rw [Finset.prod_Ico_succ_top hn1, mul_assoc]
        calc
          (∏ m ∈ Finset.Ico 1 n, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2)) *
              ((1 + 1 / (2 * (n : ℚ) + 1) ^ 2) * teleG (n + 1))
              ≤ (∏ m ∈ Finset.Ico 1 n, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2)) * teleG n := by
            refine mul_le_mul_of_nonneg_left (tele_step hn1) ?_
            exact Finset.prod_nonneg fun _ _ => by positivity
          _ ≤ teleG 1 := ih hn1
  have hprod_nonneg : 0 ≤ ∏ m ∈ Finset.Ico 1 N, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hg1 : teleG 1 = 4 / 3 := by
    simp [teleG]
    norm_num
  calc
    ∏ m ∈ Finset.Ico 1 N, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2)
        ≤ (∏ m ∈ Finset.Ico 1 N, (1 + 1 / (2 * (m : ℚ) + 1) ^ 2)) * teleG N :=
      le_mul_of_one_le_right hprod_nonneg (teleG_ge_one hN)
    _ ≤ teleG 1 := hmain
    _ = 4 / 3 := hg1

private lemma not_inA228058 {k : ℕ} (hk : OMA.S_oeis_a389079.InSeq k)
    (hcard : 3 ≤ k.primeFactors.card) : ¬ OMA.S_oeis_a389079.InA228058 k := by
  rintro ⟨_, p, j, r, hp, hp4, hr1, hcop, rfl⟩
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    omega
  have hr0 : r ≠ 0 := by omega
  have hr_odd : Odd r := by
    have hkr : Odd (p ^ (1 + 4 * j) * (r * r)) := by simpa [sq] using hk.1
    rw [Nat.odd_mul, Nat.odd_mul] at hkr
    exact hkr.2.1
  have hp_not_r : p ∉ r.primeFactors := by
    intro hmem
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hpow_ne : p ^ (1 + 4 * j) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero _ hr0
  have hpf1 : (p ^ (1 + 4 * j)).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  have hpf2 : (r ^ 2).primeFactors = r.primeFactors := Nat.primeFactors_pow r (by decide)
  have hpf_eq : (p ^ (1 + 4 * j) * r ^ 2).primeFactors = insert p r.primeFactors := by
    rw [Nat.primeFactors_mul hpow_ne hr2_ne, hpf1, hpf2]
    ext x
    simp
  have hfac_p : (p ^ (1 + 4 * j) * r ^ 2).factorization p = 1 + 4 * j := by
    rw [Nat.factorization_mul hpow_ne hr2_ne, Finsupp.coe_add, Pi.add_apply]
    have h1 : (p ^ (1 + 4 * j)).factorization p = 1 + 4 * j := by
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hp.factorization_self, mul_one]
    have h2 : (r ^ 2).factorization p = 0 := by
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hrp : r.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        rw [Nat.support_factorization]; exact hp_not_r)
      rw [hrp, mul_zero]
    rw [h1, h2, add_zero]
  have hfac_q : ∀ q ∈ r.primeFactors,
      2 ≤ (p ^ (1 + 4 * j) * r ^ 2).factorization q := by
    intro q hq
    have hqp : q ≠ p := fun heq => hp_not_r (heq ▸ hq)
    rw [Nat.factorization_mul hpow_ne hr2_ne, Finsupp.coe_add, Pi.add_apply]
    have h1 : (p ^ (1 + 4 * j)).factorization q = 0 := by
      simp [Nat.factorization_pow, hp.factorization, hqp]
    have h2 : 1 ≤ r.factorization q := factorization_pos_of_mem_primeFactors hq
    rw [h1, zero_add, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    omega
  have hcard_r : 2 ≤ r.primeFactors.card := by
    rw [hpf_eq, Finset.card_insert_of_notMem hp_not_r] at hcard
    omega
  have hodd_q : ∀ q ∈ r.primeFactors, Odd q :=
    fun q hq => hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hge3_q : ∀ q ∈ r.primeFactors, 3 ≤ q :=
    fun q hq => odd_prime_ge_three (Nat.prime_of_mem_primeFactors hq) (hodd_q q hq)
  have hq1_ex : ∃ q1 ∈ r.primeFactors, 5 ≤ q1 := by
    by_contra hnone
    push Not at hnone
    have hsub : r.primeFactors ⊆ {3} := by
      intro q hq
      have h3 := hge3_q q hq
      have h5 := hnone q hq
      have hmod := Nat.odd_iff.mp (hodd_q q hq)
      have hq3 : q = 3 := by omega
      simp [hq3]
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨q1, hq1_mem, hq1_ge5⟩ := hq1_ex
  have h_erase_nonempty : (r.primeFactors.erase q1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq1_mem]
    omega
  obtain ⟨q2, hq2_erase⟩ := h_erase_nonempty
  have hq2_mem : q2 ∈ r.primeFactors := Finset.erase_subset _ _ hq2_erase
  have hq2_ne : q2 ≠ q1 := (Finset.mem_erase.mp hq2_erase).1
  have hq2_ge3 : 3 ≤ q2 := hge3_q q2 hq2_mem
  have hp_q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
  have hq1_q : (5 : ℚ) ≤ q1 := by exact_mod_cast hq1_ge5
  have hrat := rat_ineq_of_inSeq hk
  rw [hpf_eq, Finset.prod_insert hp_not_r, Finset.prod_insert hp_not_r, hfac_p] at hrat
  -- Bound unitary factor at p and over r.primeFactors
  have hu_p : 1 + 1 / (p : ℚ) ^ (1 + 4 * j) ≤ 6 / 5 := by
    have := unit_factor_le (x₀ := (5 : ℚ)) (by norm_num) hp_q
      (e₀ := 1) (e := 1 + 4 * j) (by omega)
    linarith [show (1 + 1 / (5 : ℚ) ^ 1 : ℚ) = 6 / 5 by norm_num]
  have hu_r :
      ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤
        4 / 3 := by
    have hstep1 :
        ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤
          ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
      have hq_ge1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 3) (hge3_q q hq)
      have hq1_le : (1 : ℚ) ≤ q := by exact_mod_cast hq_ge1
      exact unit_factor_le hq1_le le_rfl (hfac_q q hq)
    let oddSet : Finset ℕ := (Finset.Ico 1 (r + 1)).image (fun m : ℕ => 2 * m + 1)
    have hsub_img : r.primeFactors ⊆ oddSet := by
      intro q hq
      have hq3 := hge3_q q hq
      have hq_odd := Nat.odd_iff.mp (hodd_q q hq)
      have hq_le : q ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.dvd_of_mem_primeFactors hq)
      rw [Finset.mem_image]
      refine ⟨(q - 1) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have hstep2 :
        ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2) ≤
          ∏ q ∈ oddSet, (1 + 1 / (q : ℚ) ^ 2) := by
      have hnonneg_r : 0 ≤ ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hge1_diff : 1 ≤ ∏ q ∈ oddSet \ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2) := by
        induction (oddSet \ r.primeFactors) using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.prod_insert has]
          have ha1 : 1 ≤ 1 + 1 / (a : ℚ) ^ 2 := le_add_of_nonneg_right (by positivity)
          exact one_le_mul_of_one_le_of_one_le ha1 ih
      calc
        ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2)
            ≤ (∏ q ∈ oddSet \ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2)) *
                (∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ 2)) :=
          le_mul_of_one_le_left hnonneg_r hge1_diff
        _ = ∏ q ∈ oddSet, (1 + 1 / (q : ℚ) ^ 2) := Finset.prod_sdiff hsub_img
    have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := by
      intro a b h
      dsimp only at h
      omega
    have hstep2' :
        ∏ q ∈ oddSet, (1 + 1 / (q : ℚ) ^ 2) =
          ∏ m ∈ Finset.Ico 1 (r + 1), (1 + 1 / (2 * (m : ℚ) + 1) ^ 2) := by
      dsimp only [oddSet]
      rw [Finset.prod_image (fun a _ b _ h => hinj h)]
      refine Finset.prod_congr rfl fun m _ => ?_
      push_cast
      rfl
    have hstep3 := prod_Ico_odd_sq_le (r + 1) (by omega)
    exact le_trans hstep1 (le_trans hstep2 (hstep2' ▸ hstep3))
  have hu_total :
      (1 + 1 / (p : ℚ) ^ (1 + 4 * j)) *
          ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤
        8 / 5 := by
    have hnonneg1 : 0 ≤ 1 + 1 / (p : ℚ) ^ (1 + 4 * j) := by positivity
    have hnonneg2 : 0 ≤ ∏ q ∈ r.primeFactors,
        (1 + 1 / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc
      (1 + 1 / (p : ℚ) ^ (1 + 4 * j)) *
          ∏ q ∈ r.primeFactors, (1 + 1 / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q)
          ≤ (6 / 5 : ℚ) * (4 / 3) := mul_le_mul hu_p hu_r hnonneg2 (by norm_num)
      _ = 8 / 5 := by norm_num
  -- Bound squarefree factor at p and over r.primeFactors
  have hs_p : (1 + (p : ℚ)) / (p : ℚ) ^ (1 + 4 * j) ≤ 6 / 5 := by
    have := sqfree_factor_le (x₀ := (5 : ℚ)) (by norm_num) hp_q
      (e₀ := 1) (e := 1 + 4 * j) (by norm_num) (by omega)
    linarith [show (1 + (5 : ℚ)) / (5 : ℚ) ^ 1 = 6 / 5 by norm_num]
  have hs_each : ∀ q ∈ r.primeFactors,
      (1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q ≤ 4 / 9 := by
    intro q hq
    have hq_q : (3 : ℚ) ≤ q := by exact_mod_cast (hge3_q q hq)
    have := sqfree_factor_le (x₀ := (3 : ℚ)) (by norm_num) hq_q (e₀ := 2) (by norm_num) (hfac_q q hq)
    linarith [show (1 + (3 : ℚ)) / (3 : ℚ) ^ 2 = 4 / 9 by norm_num]
  have hs_q1 :
      (1 + (q1 : ℚ)) / (q1 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q1 ≤ 6 / 25 := by
    have := sqfree_factor_le (x₀ := (5 : ℚ)) (by norm_num) hq1_q (e₀ := 2) (by norm_num)
      (hfac_q q1 hq1_mem)
    linarith [show (1 + (5 : ℚ)) / (5 : ℚ) ^ 2 = 6 / 25 by norm_num]
  have hs_q2 :
      (1 + (q2 : ℚ)) / (q2 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q2 ≤ 4 / 9 :=
    hs_each q2 hq2_mem
  have hs_rest :
      ∏ q ∈ (r.primeFactors.erase q1).erase q2,
          ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => by positivity) fun q hq => ?_
    have hqr : q ∈ r.primeFactors :=
      Finset.erase_subset _ _ (Finset.erase_subset _ _ hq)
    linarith [hs_each q hqr]
  have hs_r :
      ∏ q ∈ r.primeFactors,
          ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤ 8 / 75 := by
    rw [← Finset.mul_prod_erase r.primeFactors _ hq1_mem,
      ← Finset.mul_prod_erase (r.primeFactors.erase q1) _ hq2_erase]
    have hn1 : 0 ≤ (1 + (q1 : ℚ)) / (q1 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q1 := by
      positivity
    have hn2 : 0 ≤ (1 + (q2 : ℚ)) / (q2 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q2 := by
      positivity
    have hn3 : 0 ≤ ∏ q ∈ (r.primeFactors.erase q1).erase q2,
        ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul23 :
        ((1 + (q2 : ℚ)) / (q2 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q2) *
            ∏ q ∈ (r.primeFactors.erase q1).erase q2,
              ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤
          (4 / 9 : ℚ) * 1 := mul_le_mul hs_q2 hs_rest hn3 (by norm_num)
    have hmul123 :
        ((1 + (q1 : ℚ)) / (q1 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q1) *
            (((1 + (q2 : ℚ)) / (q2 : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q2) *
              ∏ q ∈ (r.primeFactors.erase q1).erase q2,
                ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q)) ≤
          (6 / 25 : ℚ) * ((4 / 9 : ℚ) * 1) :=
      mul_le_mul hs_q1 hmul23 (mul_nonneg hn2 hn3) (by norm_num)
    linarith
  have hs_total :
      ((1 + (p : ℚ)) / (p : ℚ) ^ (1 + 4 * j)) *
          ∏ q ∈ r.primeFactors,
            ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) ≤
        16 / 125 := by
    have hnonneg2 : 0 ≤ ∏ q ∈ r.primeFactors,
        ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc
      ((1 + (p : ℚ)) / (p : ℚ) ^ (1 + 4 * j)) *
          ∏ q ∈ r.primeFactors,
            ((1 + (q : ℚ)) / (q : ℚ) ^ (p ^ (1 + 4 * j) * r ^ 2).factorization q)
          ≤ (6 / 5 : ℚ) * (8 / 75) := mul_le_mul hs_p hs_r hnonneg2 (by norm_num)
      _ = 16 / 125 := by norm_num
  linarith

end OeisA389079Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a389079.main := by
  intro k hk
  have hcard := OeisA389079Proof.three_le_card_primeFactors hk
  exact ⟨OeisA389079Proof.not_inA228058 hk hcard, hcard⟩

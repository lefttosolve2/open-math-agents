import OMAStatements.S_oeis_a349756

-- Reduction oeis-a349756.R1 of A349756: square terms of a divisor sum and prime shift sequence.
-- Credit: Sudharsan Rajendiran

namespace OMA.R_oeis_a349756_R1

open OMA.S_oeis_a349756
open Finset
open scoped Nat

private theorem nextPrime_prime (p : ℕ) : Nat.Prime (nextPrime p) :=
  Nat.prime_nth_prime _

private theorem lt_nextPrime (p : ℕ) : p < nextPrime p :=
  Nat.le_nth_count Nat.infinite_setOfPred_prime (p + 1)

private theorem nextPrime_le {p q : ℕ} (hq : q.Prime) (hpq : p < q) : nextPrime p ≤ q := by
  unfold nextPrime Nat.primeCounting Nat.primeCounting'
  rw [← Nat.nth_count hq]
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.count_monotone _ hpq)

private theorem nextPrime_two : nextPrime 2 = 3 :=
  le_antisymm (nextPrime_le Nat.prime_three (by decide)) (lt_nextPrime 2)

private theorem sigma_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]

private theorem sigma_pos {n : ℕ} (hn : n ≠ 0) : 0 < sigma n := by
  unfold sigma
  exact (show 0 < (1 : ℕ) by decide).trans_le
    (Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hn))

private theorem sigma_square_product {m : ℕ} (hm : m ≠ 0) :
    sigma (m ^ 2) = ∏ p ∈ m.primeFactors, ∑ i ∈ range (2 * m.factorization p + 1), p ^ i := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hm),
    Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow]
  simp

private theorem sum_powers_mod_one {q p : ℕ} (h : p ≡ 1 [MOD q]) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) ≡ n [MOD q] := by
  have hs : (∑ i ∈ range n, p ^ i) ≡ (∑ _i ∈ range n, (1 : ℕ)) [MOD q] :=
    Nat.ModEq.sum fun i _ => by simpa using h.pow i
  simpa using hs

private theorem sum_powers_odd {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Odd (∑ i ∈ range (2 * e + 1), p ^ i) := by
  rcases hp.eq_two_or_odd with rfl | hp
  · have hgeom := geom_sum_mul_add (1 : ℕ) (2 * e + 1)
    simp only [Nat.reduceAdd, mul_one] at hgeom
    have heven : 2 ∣ 2 ^ (2 * e + 1) := by rw [pow_succ]; exact dvd_mul_left 2 _
    rw [← hgeom] at heven
    exact Nat.odd_iff.mpr (by omega)
  · have h : p ≡ 1 [MOD 2] := by simpa [Nat.ModEq] using hp
    have hs := sum_powers_mod_one h (2 * e + 1)
    exact Nat.odd_iff.mpr (by simpa [Nat.ModEq] using hs)

private theorem sigma_square_odd {m : ℕ} (hm : m ≠ 0) : Odd (sigma (m ^ 2)) := by
  rw [sigma_square_product hm]
  apply Finset.prod_induction _ (fun x : ℕ => Odd x)
  · exact fun _ _ => Odd.mul
  · exact odd_one
  · exact fun p hp => sum_powers_odd (Nat.prime_of_mem_primeFactors hp) _

/-- On positive squares the odd-part condition is precisely divisibility by the prime shift. -/
theorem square_mem_iff {m : ℕ} (hm : m ≠ 0) : InSeq (m ^ 2) ↔ sigma (m ^ 2) ∣ primeShift (m ^ 2) := by
  have ho := Nat.odd_iff.mp (sigma_square_odd hm)
  have htwo : ¬ 2 ∣ sigma (m ^ 2) := by omega
  have hodd : oddPart (sigma (m ^ 2)) = sigma (m ^ 2) := by
    simp [oddPart, Nat.factorization_eq_zero_of_not_dvd htwo]
  simp [InSeq, hodd, pow_pos (Nat.pos_of_ne_zero hm), eq_comm (a := sigma (m ^ 2)),
    Nat.gcd_eq_left_iff_dvd]

private theorem primeShift_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primeShift (p ^ e) = nextPrime p ^ e := by
  rw [primeShift, hp.factorization_pow]
  exact Finsupp.prod_single_index (h := fun p e => nextPrime p ^ e) (pow_zero _)

/-- A prime square never satisfies the sequence condition. -/
theorem prime_square_excluded {p : ℕ} (hp : p.Prime) : ¬ InSeq (p ^ 2) := by
  intro h
  have hd := (square_mem_iff hp.ne_zero).mp h
  rw [primeShift_pow hp, sigma_pow hp] at hd
  have hs : (∑ i ∈ range (2 + 1), p ^ i) = p ^ 2 + p + 1 := by
    simp [Finset.sum_range_succ]; ac_rfl
  rw [hs] at hd
  obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hnextle := (nextPrime_le hq hpq).trans hqle
  have hnextgt := lt_nextPrime p
  have hple := hp.two_le
  have hmin : nextPrime p < p ^ 2 + p + 1 := by nlinarith
  have hmax : p ^ 2 + p + 1 < nextPrime p ^ 2 := by
    have hle : (p + 1) ^ 2 ≤ nextPrime p ^ 2 := Nat.pow_le_pow_left (by omega) _
    nlinarith
  obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow (nextPrime_prime p)).mp hd
  interval_cases j <;> simp_all

private theorem sigma_two_even_mod_three (e : ℕ) : sigma (2 ^ (2 * e)) ≡ 1 [MOD 3] := by
  rw [sigma_pow Nat.prime_two]
  have hgeom := geom_sum_mul_add (1 : ℕ) (2 * e + 1)
  simp only [Nat.reduceAdd, mul_one] at hgeom
  have hsquare : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  have hpow : 2 ^ (2 * e + 1) ≡ 1 + 1 [MOD 3] := by
    rw [pow_succ, pow_mul]
    simpa using (hsquare.pow e).mul_right 2
  rw [← hgeom] at hpow
  exact Nat.ModEq.add_right_cancel' 1 hpow

/-- The only power of two that can be a square term is one. -/
theorem two_power_square_excluded {e : ℕ} (he : 0 < e) : ¬ InSeq ((2 ^ e) ^ 2) := by
  intro h
  have hd := (square_mem_iff (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))).mp h
  rw [← pow_mul, mul_comm e, primeShift_pow Nat.prime_two, nextPrime_two] at hd
  have hn := sigma_two_even_mod_three e
  have hnd : ¬ 3 ∣ sigma (2 ^ (2 * e)) := by
    intro h3
    have hzero := (Nat.modEq_zero_iff_dvd.mpr h3).symm.trans hn
    exact (by decide : ¬ (0 ≡ 1 [MOD 3])) hzero
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have hjzero : j = 0 := by
    by_contra hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjn
    apply hnd
    rw [hj, pow_succ]
    exact dvd_mul_left _ _
  rw [hjzero, pow_zero] at hj
  have hge : 2 ^ (2 * e) ≤ sigma (2 ^ (2 * e)) := by
    rw [sigma_pow Nat.prime_two]
    apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    simp
  have ht : 1 < 2 ^ (2 * e) := one_lt_pow₀ (by decide) (by omega)
  omega

private theorem primeShift_square_product (m : ℕ) :
    primeShift (m ^ 2) = ∏ p ∈ m.primeFactors, nextPrime p ^ (2 * m.factorization p) := by
  rw [primeShift, Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0),
    Nat.factorization_pow]
  simp

/-- Each prime factor of the square root supplies its doubled exponent to its successor prime. -/
theorem shift_square_valuation (m q : ℕ) : (primeShift (m ^ 2)).factorization q =
    ∑ p ∈ m.primeFactors, if nextPrime p = q then 2 * m.factorization p else 0 := by
  rw [primeShift_square_product,
    Nat.factorization_prod (fun p _ => pow_ne_zero _ (nextPrime_prime p).ne_zero), Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [(nextPrime_prime p).factorization_pow, Finsupp.single_apply]

private theorem shift_prime_gt_minFac {m q : ℕ} (hq : q.Prime) (hd : q ∣ primeShift (m ^ 2)) :
    m.minFac < q := by
  rw [primeShift_square_product] at hd
  obtain ⟨p, hp, hqpow⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp hd
  have hqeq := ((nextPrime_prime p).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqpow)
  have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
    (Nat.dvd_of_mem_primeFactors hp)
  exact hmin.trans_lt (hqeq ▸ lt_nextPrime p)

/-- A square term cannot have an odd common factor of `p - 1` and `2 v_p(m) + 1`
when `p` is the least prime factor of its square root `m`. -/
theorem least_prime_exponent_coprime {m : ℕ} (hm : 1 < m) (h : InSeq (m ^ 2)) :
    Nat.Coprime (m.minFac - 1) (2 * m.factorization m.minFac + 1) := by
  let p := m.minFac
  let l := 2 * m.factorization p + 1
  let d := Nat.gcd (p - 1) l
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hm0 : m ≠ 0 := by omega
  have hpd : p ∣ m := Nat.minFac_dvd m
  have hps : p ∈ m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm0).mpr ⟨hp, hpd⟩
  change d = 1
  by_contra hd
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqp : q ∣ p - 1 := hqd.trans (Nat.gcd_dvd_left _ _)
  have hql : q ∣ l := hqd.trans (Nat.gcd_dvd_right _ _)
  have hres : p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hqp).symm
  have hsum : q ∣ ∑ i ∈ range l, p ^ i :=
    Nat.modEq_zero_iff_dvd.mp ((sum_powers_mod_one hres l).trans hql.modEq_zero_nat)
  have hlocal : (∑ i ∈ range l, p ^ i) ∣ sigma (m ^ 2) := by
    rw [sigma_square_product hm0]
    exact Finset.dvd_prod_of_mem _ hps
  have hbound := shift_prime_gt_minFac hq (hsum.trans (hlocal.trans ((square_mem_iff hm0).mp h)))
  have hsmall := Nat.le_of_dvd (show 0 < p - 1 by have := hp.one_lt; omega) hqp
  change p < q at hbound
  omega

private theorem primeShift_pos (m : ℕ) : 0 < primeShift (m ^ 2) := by
  rw [primeShift_square_product]
  exact Finset.prod_pos fun p _ => pow_pos (nextPrime_prime p).pos _

/-- On positive squares, membership is equivalent to a prime-by-prime valuation bound. -/
theorem square_mem_iff_valuations {m : ℕ} (hm : m ≠ 0) : InSeq (m ^ 2) ↔
    ∀ q : ℕ, q.Prime → (sigma (m ^ 2)).factorization q ≤ (primeShift (m ^ 2)).factorization q := by
  rw [square_mem_iff hm,
    ← Nat.factorization_le_iff_dvd (sigma_pos (pow_ne_zero 2 hm)).ne' (primeShift_pos m).ne']
  constructor
  · intro h q _
    exact h q
  · intro h q
    by_cases hq : q.Prime
    · exact h q hq
    · rw [(Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hq)]
      exact Nat.zero_le _

/-- Find a valuation obstruction for each surviving odd square root. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → Odd m → ¬ m.Prime →
  Nat.Coprime (m.minFac - 1) (2 * m.factorization m.minFac + 1) →
  ∃ q : ℕ, q.Prime ∧
    (∑ p ∈ m.primeFactors, if nextPrime p = q then 2 * m.factorization p else 0) <
      (sigma (m ^ 2)).factorization q

/-- Find a valuation obstruction for each surviving even square root. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → Even m → (∀ e : ℕ, m ≠ 2 ^ e) →
  ∃ q : ℕ, q.Prime ∧
    (∑ p ∈ m.primeFactors, if nextPrime p = q then 2 * m.factorization p else 0) <
      (sigma (m ^ 2)).factorization q


/-- The original conjecture is equivalent to finding a valuation obstruction on the remaining roots. -/
theorem square_exclusion_iff : (∀ k : ℕ, InSeq k → IsSquare k → k = 1) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have obstruction (m : ℕ) (hm : 1 < m) : ∃ q : ℕ, q.Prime ∧
        (∑ p ∈ m.primeFactors, if nextPrime p = q then 2 * m.factorization p else 0) <
          (sigma (m ^ 2)).factorization q := by
      have hnot : ¬ InSeq (m ^ 2) := by
        intro hterm
        have heq := h (m ^ 2) hterm ⟨m, by ring⟩
        have hgt : 1 < m ^ 2 := one_lt_pow₀ hm (by decide)
        omega
      rw [square_mem_iff_valuations (by omega : m ≠ 0)] at hnot
      push Not at hnot
      simpa only [shift_square_valuation] using hnot
    exact ⟨fun m hm _ _ _ => obstruction m hm, fun m hm _ _ => obstruction m hm⟩
  · rintro ⟨hodd, heven⟩ k hterm ⟨m, hk⟩
    subst k
    rw [← sq] at hterm ⊢
    by_contra hnot
    have hm1 : 1 < m := by
      by_contra! hmle
      interval_cases m <;> simp_all [InSeq]
    have hprime : ¬ m.Prime := fun hp => prime_square_excluded hp hterm
    have htwo : ∀ e : ℕ, m ≠ 2 ^ e := by
      intro e heq
      have he : 0 < e := by
        by_contra! hzero
        have hezero : e = 0 := by omega
        simp [hezero] at heq
        omega
      exact two_power_square_excluded he (heq ▸ hterm)
    have hobstruction : ∃ q : ℕ, q.Prime ∧
        (∑ p ∈ m.primeFactors, if nextPrime p = q then 2 * m.factorization p else 0) <
          (sigma (m ^ 2)).factorization q := by
      rcases Nat.even_or_odd m with he | ho
      · exact heven m hm1 he htwo
      · exact hodd m hm1 ho hprime (least_prime_exponent_coprime hm1 hterm)
    obtain ⟨q, hq, hv⟩ := hobstruction
    rw [← shift_square_valuation] at hv
    exact hv.not_ge ((square_mem_iff_valuations (by omega : m ≠ 0)).mp hterm q hq)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349756.main :=
  fun h1 h2 => square_exclusion_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a349756_R1

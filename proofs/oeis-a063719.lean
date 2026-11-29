import OMAStatements.S_oeis_a063719
import Mathlib

/-!
OEIS A063719, assuming that the only Fermat primes are `F_0, ..., F_4`.

The unitary divisor sum is multiplicative on coprime arguments and equals `p ^ k + 1` at a prime
power, so it is prime only at `x = 2 ^ e` with `2 ^ e + 1` prime; under the assumption
`e ∈ {1, 2, 4, 8, 16}`. If `n - φ(n) = 2 ^ e` with `e ≥ 1` then `n` is even, `n = 2 ^ (a + 1) m`
with `m` odd, and `2 ^ a (2 m - φ(m)) = 2 ^ e`, so `2 m - φ(m) = 2 ^ k` with `a + k = e`. Either
`m = 1` and `n = 2 ^ (e + 1)`, or `m = q ^ (i + 1) r` for an odd prime `q` not dividing `r`; then
`q ^ i` divides `2 ^ k`, so `i = 0`, and `r > 1` is impossible modulo 4, so `m = q = 2 ^ k - 1` is
a Mersenne prime with `2 ≤ k ≤ e`. Running over `e` and `k` gives exactly the seventeen numbers.
-/

namespace OMA.A063719

open OMA.S_oeis_a063719

lemma mem_U {x d : ℕ} (hx : x ≠ 0) :
    d ∈ x.divisors.filter (fun d => Nat.Coprime d (x / d)) ↔
      ∃ c, x = d * c ∧ Nat.Coprime d c := by
  rw [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨c, rfl⟩, -⟩, h⟩
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h0 => hx (by simp [h0]))
    rw [Nat.mul_div_cancel_left _ hd] at h
    exact ⟨c, rfl, h⟩
  · rintro ⟨c, rfl, h⟩
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h0 => hx (by simp [h0]))
    refine ⟨⟨dvd_mul_right _ _, hx⟩, ?_⟩
    rwa [Nat.mul_div_cancel_left _ hd]

lemma usigma_eq (x : ℕ) :
    usigma x = ∑ d ∈ x.divisors.filter (fun d => Nat.Coprime d (x / d)), d := rfl

lemma usigma_zero : usigma 0 = 0 := by simp [usigma]

lemma usigma_one : usigma 1 = 1 := by decide

lemma usigma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : usigma (p ^ k) = 1 + p ^ k := by
  have hne : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have h1 : (1 : ℕ) ≠ p ^ k := (Nat.one_lt_pow (by omega) hp.one_lt).ne
  have hU : (p ^ k).divisors.filter (fun d => Nat.Coprime d (p ^ k / d)) = {1, p ^ k} := by
    ext d
    rw [mem_U hne]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, hc, hcop⟩
      have hd : d ∣ p ^ k := ⟨c, hc⟩
      have hc' : c ∣ p ^ k := ⟨d, by rw [hc, mul_comm]⟩
      obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hc'
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · left; simp
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · right; simpa using hc.symm
        · exfalso
          have h := Nat.dvd_gcd (dvd_pow_self p hi0.ne') (dvd_pow_self p hj0.ne')
          rw [Nat.Coprime.gcd_eq_one hcop] at h
          exact hp.one_lt.ne' (Nat.dvd_one.1 h)
    · rintro (rfl | rfl)
      · exact ⟨p ^ k, by simp, Nat.coprime_one_left _⟩
      · exact ⟨1, by simp, Nat.coprime_one_right _⟩
  rw [usigma_eq, hU, Finset.sum_pair h1]

lemma usigma_mul {a b : ℕ} (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    usigma (a * b) = usigma a * usigma b := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  rw [usigma_eq a, usigma_eq b, usigma_eq (a * b), Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 * p.2) (fun d => (Nat.gcd a d, Nat.gcd b d))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d1, d2⟩ h
    rw [Finset.mem_product, mem_U ha, mem_U hb] at h
    obtain ⟨⟨c1, rfl, h1⟩, ⟨c2, rfl, h2⟩⟩ := h
    rw [mem_U hab0]
    refine ⟨c1 * c2, by ring, ?_⟩
    have hab' := Nat.coprime_mul_iff_left.1 hab
    have h3 := Nat.coprime_mul_iff_right.1 hab'.1
    have h4 := Nat.coprime_mul_iff_right.1 hab'.2
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨h1, h3.2⟩, Nat.coprime_mul_iff_right.2 ⟨h4.1.symm, h2⟩⟩
  · intro d h
    rw [mem_U hab0] at h
    obtain ⟨c, hc, hcop⟩ := h
    rw [Finset.mem_product, mem_U ha, mem_U hb]
    refine ⟨⟨Nat.gcd a c, ?_, ?_⟩, ⟨Nat.gcd b c, ?_, ?_⟩⟩
    · rw [← Nat.Coprime.gcd_mul a hcop, ← hc, Nat.gcd_eq_left (dvd_mul_right a b)]
    · exact Nat.Coprime.gcd_both a a hcop
    · rw [← Nat.Coprime.gcd_mul b hcop, ← hc, Nat.gcd_eq_left (dvd_mul_left b a)]
    · exact Nat.Coprime.gcd_both b b hcop
  · rintro ⟨d1, d2⟩ h
    have hd1 : d1 ∣ a :=
      Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter _ (Finset.mem_product.1 h).1)
    have hd2 : d2 ∣ b :=
      Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter _ (Finset.mem_product.1 h).2)
    have e1 : Nat.gcd a (d1 * d2) = d1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel_right d1 (Nat.Coprime.coprime_dvd_right hd2 hab).symm,
        Nat.gcd_eq_right hd1]
    have e2 : Nat.gcd b (d1 * d2) = d2 := by
      rw [Nat.Coprime.gcd_mul_left_cancel_right d2 (Nat.Coprime.coprime_dvd_left hd1 hab),
        Nat.gcd_eq_right hd2]
    exact Prod.ext e1 e2
  · intro d h
    have hd : d ∣ a * b := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter _ h)
    have e := Nat.Coprime.gcd_mul d hab
    rw [Nat.gcd_eq_left hd] at e
    rw [Nat.gcd_comm a d, Nat.gcd_comm b d]
    exact e.symm
  · intro p _
    rfl

lemma pow_of_usigma_prime {x : ℕ} (h : (usigma x).Prime) :
    ∃ e, 1 ≤ e ∧ x = 2 ^ e ∧ (2 ^ e + 1).Prime := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [usigma_zero] at h
    exact Nat.not_prime_zero h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with ⟨k, rfl⟩ | ⟨p, hp, hpx, hodd⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      rw [pow_zero, usigma_one] at h
      exact Nat.not_prime_one h
    · refine ⟨k, hk, rfl, ?_⟩
      rw [usigma_prime_pow Nat.prime_two hk, add_comm] at h
      exact h
  · exfalso
    obtain ⟨j, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 p hp.ne_one
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [pow_zero, one_mul] at hpx
        exact absurd hpx hr
      · exact hj
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hx0
    have hcop : Nat.Coprime (p ^ j) r :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)
    rw [usigma_mul hcop (pow_ne_zero _ hp.ne_zero) hr0, usigma_prime_pow hp hj] at h
    have h2 : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
    rcases Nat.prime_mul_iff.1 h with ⟨h1, -⟩ | ⟨-, h1⟩
    · have heven : Even (1 + p ^ j) := Odd.add_odd odd_one hodd.pow
      have := (Nat.Prime.even_iff h1).1 heven
      omega
    · omega

lemma classify {n e : ℕ} (hn : 1 ≤ n) (he : 1 ≤ e) (h : n - n.totient = 2 ^ e) :
    n = 2 ^ (e + 1) ∨
      ∃ a k, 2 ≤ k ∧ (2 ^ k - 1).Prime ∧ a + k = e ∧ n = 2 ^ (a + 1) * (2 ^ k - 1) := by
  have hle := Nat.totient_le n
  have h2e : Even (2 ^ e) := Nat.even_pow.2 ⟨even_two, by omega⟩
  have hpos : 0 < 2 ^ e := by positivity
  have hev : Even n := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases Nat.lt_or_ge 2 n with h2 | h2
    · have h3 : Odd (n - n.totient) := Nat.Odd.sub_even hle hodd (Nat.totient_even h2)
      rw [h] at h3
      exact (Nat.not_even_iff_odd.2 h3) h2e
    · have h1 : n = 1 := by
        rcases hodd with ⟨t, ht⟩
        omega
      subst h1
      rw [Nat.totient_one] at h
      omega
  obtain ⟨A, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hA : A ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hev
    exact (Nat.not_even_iff_odd.2 hm) hev
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hA
  have hcop : Nat.Coprime (2 ^ (a + 1)) m :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  have hφ : Nat.totient (2 ^ (a + 1) * m) = 2 ^ a * m.totient := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  rw [hφ] at h
  have hmle := Nat.totient_le m
  obtain ⟨t, ht⟩ : ∃ t, 2 * m = t + m.totient := ⟨2 * m - m.totient, by omega⟩
  have key : 2 ^ a * t = 2 ^ e := by
    rw [← h]
    symm
    apply Nat.sub_eq_of_eq_add
    calc 2 ^ (a + 1) * m = 2 ^ a * (2 * m) := by ring
      _ = 2 ^ a * (t + m.totient) := by rw [ht]
      _ = 2 ^ a * t + 2 ^ a * m.totient := by ring
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ key)
  have hak : a + k = e := by
    rw [← pow_add] at key
    exact Nat.pow_right_injective (le_refl 2) key
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · left
    have hm' : m = 1 := by
      rcases hm with ⟨s, hs⟩
      omega
    subst hm'
    rw [Nat.totient_one] at ht
    have hk0 : k = 0 := by
      by_contra hk0
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hk0
    have hae : a = e := by omega
    subst hae
    ring
  · right
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨s, hs⟩
      omega
    have hm0 : m ≠ 0 := by omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hqodd : Odd q := hm.of_dvd_nat hqm
    obtain ⟨j, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 q hq.ne_one
    have hj : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hqm
      exact hr hqm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hm0
    have hrodd : Odd r := hm.of_dvd_nat (dvd_mul_left r _)
    have hcop2 : Nat.Coprime (q ^ (i + 1)) r :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hr)
    have hφm : Nat.totient (q ^ (i + 1) * r) = q ^ i * (q - 1) * r.totient := by
      rw [Nat.totient_mul hcop2, Nat.totient_prime_pow_succ hq]
    rw [hφm] at ht
    have hdiv : q ^ i ∣ 2 ^ k := by
      have h1 : q ^ i ∣ 2 * (q ^ (i + 1) * r) := ⟨2 * (q * r), by ring⟩
      have h2 : q ^ i ∣ q ^ i * (q - 1) * r.totient := ⟨(q - 1) * r.totient, by ring⟩
      rw [ht] at h1
      exact (Nat.dvd_add_iff_left h2).2 h1
    have hi : i = 0 := by
      by_contra hi
      have h1 : q ∣ 2 ^ k := dvd_trans (dvd_pow_self q hi) hdiv
      have h2 : q ∣ 2 := hq.dvd_of_dvd_pow h1
      have h3 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2
      subst h3
      exact absurd hqodd (by decide)
    subst hi
    simp only [zero_add, pow_one, pow_zero, one_mul] at ht ⊢
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      rcases hqodd with ⟨u, hu⟩
      omega
    rcases Nat.lt_or_ge r 2 with hr1 | hr2
    · have hr' : r = 1 := by omega
      subst hr'
      simp only [Nat.totient_one, mul_one] at ht ⊢
      have hq2k : q = 2 ^ k - 1 := by omega
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with hlt | hge
        · exfalso
          interval_cases k <;> omega
        · exact hge
      refine ⟨a, k, hk2, ?_, hak, ?_⟩
      · rw [← hq2k]
        exact hq
      · rw [← hq2k]
    · exfalso
      obtain ⟨u, hu⟩ := hqodd
      obtain ⟨w, hw⟩ := hrodd
      obtain ⟨v, hv⟩ := Nat.totient_even (by omega : 2 < r)
      have hφr_lt : r.totient < r := Nat.totient_lt r (by omega)
      have hvw : v ≤ w := by omega
      have hu1 : 1 ≤ u := by omega
      have hq1 : q - 1 = 2 * u := by omega
      rw [hq1, hv, hu, hw] at ht
      have e1 : 2 * ((2 * u + 1) * (2 * w + 1)) = 8 * (u * w) + 4 * u + 4 * w + 2 := by ring
      have e2 : 2 * u * (v + v) = 4 * (u * v) := by ring
      rw [e1, e2] at ht
      have huv : u * v ≤ u * w := Nat.mul_le_mul_left u hvw
      have hn1 := Nat.zero_le (u * w)
      have hn2 := Nat.zero_le (u * v)
      rcases k with _ | _ | k
      all_goals
        simp only [pow_zero, pow_succ] at ht
        omega

lemma term_pow {e : ℕ} (he : 1 ≤ e) (hF : (2 ^ e + 1).Prime) : IsTerm (2 ^ (e + 1)) := by
  refine ⟨Nat.one_le_two_pow, ?_⟩
  have h1 : 2 ^ (e + 1) - Nat.totient (2 ^ (e + 1)) = 2 ^ e := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
    omega
  rw [h1, usigma_prime_pow Nat.prime_two he, add_comm]
  exact hF

lemma term_of {a k : ℕ} (hk : 2 ≤ k) (hkp : (2 ^ k - 1).Prime)
    (hF : (2 ^ (a + k) + 1).Prime) : IsTerm (2 ^ (a + 1) * (2 ^ k - 1)) := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ k = s + 2 := ⟨2 ^ k - 2, by omega⟩
  have hq' : 2 ^ k - 1 = s + 1 := by omega
  rw [hq'] at hkp ⊢
  have hsev : Even s := by
    have h2 : Even (s + 2) := by
      rw [← hs]
      exact Nat.even_pow.2 ⟨even_two, by omega⟩
    rcases h2 with ⟨c, hc⟩
    exact ⟨c - 1, by omega⟩
  have hcop : Nat.Coprime (2 ^ (a + 1)) (s + 1) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hsev.add_one)
  refine ⟨Nat.mul_pos Nat.one_le_two_pow hkp.pos, ?_⟩
  have h1 : 2 ^ (a + 1) * (s + 1) - Nat.totient (2 ^ (a + 1) * (s + 1)) = 2 ^ (a + k) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime hkp,
      pow_add 2 a k, hs]
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.add_sub_cancel, Nat.reduceSub, mul_one]
    ring
  rw [h1, usigma_prime_pow Nat.prime_two (by omega), add_comm]
  exact hF

end OMA.A063719

open OMA.S_oeis_a063719 OMA.A063719 in
theorem OMA.solution : type_of% @OMA.S_oeis_a063719.main := by
  intro hF
  ext n
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨e, he, hx, hprime⟩ := pow_of_usigma_prime hp
    have hE : e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8 ∨ e = 16 := by
      obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hprime
      have hm := hF m hprime
      interval_cases m <;> simp
    rcases classify hn he hx with h | ⟨a, k, hk2, hkp, hak, h⟩
    · subst h
      rcases hE with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · obtain rfl : a = e - k := by omega
      have hke : k ≤ e := by omega
      subst h
      rcases hE with rfl | rfl | rfl | rfl | rfl <;> interval_cases k <;>
        first
          | (exfalso; norm_num at hkp; done)
          | norm_num
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · have h := term_pow (e := 1) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 0) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_pow (e := 2) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 1) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_pow (e := 4) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 6) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 5) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 3) (k := 5) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 1) (k := 7) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_pow (e := 8) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 14) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 13) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 11) (k := 5) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 9) (k := 7) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_of (a := 3) (k := 13) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := term_pow (e := 16) (by norm_num) (by norm_num)
      norm_num at h
      exact h

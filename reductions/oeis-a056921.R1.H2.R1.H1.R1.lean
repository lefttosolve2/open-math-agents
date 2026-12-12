import OMAReductions.R_oeis_a056921_R1_H2_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
# Reduction of step H1 of R1.H2.R1 for OEIS A056921: the composites divisible by 5

Target `OMA.R_oeis_a056921_R1_H2_R1.H1`: no odd composite `n` with `5 ∣ n` and no odd divisor
in `[3, 999]` other than 5 divides `a (n - 1)`.

Write `n = 5 t`.  Then `5 ∤ t` (25 is a forbidden divisor), and by the antiperiod
`a (k + 4 m) ≡ -a k (mod m)` of the merged R1 (odd `m`):
* `5 ∣ a (5 t - 1)` forces `t ≡ 1 (mod 4)`, because otherwise `5 t - 1 ≡ 14 (mod 20)` and
  `5 ∤ a 14`;
* `t ∣ a (5 t - 1)` gives `t ∣ a (t - 1)`, as `5 t - 1 = (t - 1) + 4 t`.
So `t ≡ 1 (mod 4)` is a counterexample whose prime factors all exceed 999.  A least such `t`
has no proper divisor `s > 1` with `s ≡ 1 (mod 4)` (else `t / s` is a smaller one), hence is
a prime `≡ 1 (mod 4)`, a square `p ^ 2`, or a product `p q` of distinct primes `≡ 3 (mod 4)`.
For the last case `p ∣ a (p q - 1) ↔ p ∣ a (3 p - 1)` since `q ≡ 3 (mod 4)`.

Conversely (`converse` below) each of `H1`, `H2`, `H3` follows from the target: a counterexample
`t ≡ 1 (mod 4)` with large prime factors lifts to the counterexample `5 t` of the target class.
So the target is equivalent to `H1 ∧ H2 ∧ H3`.

Numerics (not used): `H1` and `H2`'s premise `p ∣ a (3 p - 1)` have no solution `p < 3 * 10 ^ 5`;
`p = 24305299` (prime, `≡ 3 (mod 4)`) satisfies `p ∣ a (3 p - 1)`, but `p ^ 2 ∤ a (p ^ 2 - 1)`.
So `H2` says that 24305299 is the only prime above 999 with `p ≡ 3 (mod 4)` and `p ∣ a (3 p - 1)`.
-/

open OMA.S_oeis_a056921

namespace OMA.R_oeis_a056921_R1_H2_R1_H1_R1

/-- Primes `≡ 1 (mod 4)` above 999 are not counterexamples. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 999 < p → p % 4 = 1 → ¬ p ∣ a (p - 1)

/-- At most one prime `p ≡ 3 (mod 4)` above 999 satisfies `p ∣ a (3 p - 1)`. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 999 < p → 999 < q → p % 4 = 3 → q % 4 = 3 →
    p ≠ q → p ∣ a (3 * p - 1) → ¬ q ∣ a (3 * q - 1)

/-- Squares of primes `≡ 3 (mod 4)` above 999 are not counterexamples. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 999 < p → p % 4 = 3 → ¬ p ^ 2 ∣ a (p ^ 2 - 1)

/-- Antiperiod in divisibility form. -/
lemma dvd_shift (m s k : ℕ) (hm : Odd m) : m ∣ a (k + 4 * m * s) ↔ m ∣ a k := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    OMA.R_oeis_a056921_R1_H2_R1.shift m s k hm]
  constructor
  · intro h
    rcases neg_one_pow_eq_or (ZMod m) s with h1 | h1 <;> rw [h1] at h <;> simpa using h
  · intro h
    rw [h, mul_zero]

/-- For `q ≡ 3 (mod 4)` the test `p ∣ a (p q - 1)` is the test `p ∣ a (3 p - 1)`. -/
lemma dvd_pq (p q : ℕ) (hp : Odd p) (hq : q % 4 = 3) :
    p ∣ a (p * q - 1) ↔ p ∣ a (3 * p - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, q = 4 * v + 3 := ⟨q / 4, by omega⟩
  have hp1 : 1 ≤ p := hp.pos
  have e : p * (4 * v + 3) = 4 * p * v + 3 * p := by ring
  have h : p * (4 * v + 3) - 1 = (3 * p - 1) + 4 * p * v := by omega
  rw [h]
  exact dvd_shift p v _ hp

/-- For `s ≡ 1 (mod 4)` a counterexample `s d` descends to `d`. -/
lemma dvd_sd (s d : ℕ) (hd : Odd d) (hs : s % 4 = 1) :
    d ∣ a (s * d - 1) ↔ d ∣ a (d - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = 4 * u + 1 := ⟨s / 4, by omega⟩
  have hd1 : 1 ≤ d := hd.pos
  have e : (4 * u + 1) * d = 4 * d * u + d := by ring
  have h : (4 * u + 1) * d - 1 = (d - 1) + 4 * d * u := by omega
  rw [h]
  exact dvd_shift d u _ hd

lemma mul_mod_four (x y : ℕ) : x * y % 4 = (x % 4) * (y % 4) % 4 := Nat.mul_mod x y 4

lemma not_dvd_a14 : ¬ 5 ∣ a 14 := by decide

lemma dvd_a4 : 5 ∣ a 4 := by decide

/-- No divisor in `[2, 999]` as soon as every prime factor exceeds 999. -/
lemma big_of_primes (t : ℕ) (h : ∀ r : ℕ, r.Prime → r ∣ t → 999 < r) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 999 → ¬ m ∣ t := by
  intro m h2 h9 hm
  have hr := Nat.minFac_prime (show m ≠ 1 by omega)
  have hle := Nat.minFac_le (show 0 < m by omega)
  have := h _ hr ((Nat.minFac_dvd m).trans hm)
  omega

/-- The core descent: no `t ≡ 1 (mod 4)` without divisors in `[2, 999]` divides `a (t - 1)`. -/
theorem descent (h1 : H1) (h2 : H2) (h3 : H3) : ∀ t : ℕ, t % 4 = 1 → 1 < t →
    (∀ m : ℕ, 2 ≤ m → m ≤ 999 → ¬ m ∣ t) → ¬ t ∣ a (t - 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro h4 ht1 hsm hdvd
  have big : ∀ r : ℕ, 2 ≤ r → r ∣ t → 999 < r := by
    intro r hr hrt
    by_contra hc
    exact hsm r hr (by omega) hrt
  have todd : Odd t := Nat.odd_iff.2 (by omega)
  by_cases hs : ∃ s, s ∣ t ∧ 1 < s ∧ s < t ∧ s % 4 = 1
  · obtain ⟨s, ⟨d, rfl⟩, hs1, hst, hs4⟩ := hs
    have hd4 : d % 4 = 1 := by
      have := mul_mod_four s d
      rw [hs4, h4] at this
      have : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases hh : d % 4 <;> omega
    have hd1 : 1 < d := by
      by_contra hc
      have : d ≤ 1 := by omega
      have : s * d ≤ s * 1 := Nat.mul_le_mul_left s this
      omega
    have hdlt : d < s * d := by nlinarith
    have hdodd : Odd d := Nat.odd_iff.2 (by omega)
    exact ih d hdlt hd4 hd1 (fun m hm2 hm9 hm => hsm m hm2 hm9 (dvd_mul_of_dvd_right hm s))
      ((dvd_sd s d hdodd hs4).1 ((dvd_mul_left d s).trans hdvd))
  · push Not at hs
    by_cases htp : t.Prime
    · exact h1 t htp (big t (by omega) dvd_rfl) h4 hdvd
    · set p := t.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hplt : p < t := (Nat.not_prime_iff_minFac_lt (by omega)).1 htp
      obtain ⟨r, hr⟩ : p ∣ t := Nat.minFac_dvd t
      have hpodd : Odd p := Odd.of_dvd_nat todd ⟨r, hr⟩
      have hp4 : p % 4 = 3 := by
        have := hs p ⟨r, hr⟩ hp.one_lt hplt
        have := Nat.odd_iff.1 hpodd
        omega
      have hpbig : 999 < p := big p hp.two_le ⟨r, hr⟩
      have hr1 : 1 < r := by
        by_contra hc
        have : r ≤ 1 := by omega
        have : p * r ≤ p * 1 := Nat.mul_le_mul_left p this
        omega
      have hr4 : r % 4 = 3 := by
        have := mul_mod_four p r
        rw [← hr, h4, hp4] at this
        have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
        interval_cases hh : r % 4 <;> omega
      by_cases hrp : r.Prime
      · have hrbig : 999 < r := big r hrp.two_le ⟨p, by rw [hr, mul_comm]⟩
        by_cases hpr : p = r
        · apply h3 p hp hpbig hp4
          have htpp : t = p * p := by rw [hr, ← hpr]
          rw [sq, ← htpp]
          exact hdvd
        · have hrodd : Odd r := Nat.odd_iff.2 (by omega)
          have hpd : p ∣ a (3 * p - 1) := by
            rw [← dvd_pq p r hpodd hr4, ← hr]
            exact (Dvd.intro r hr.symm).trans hdvd
          have hrd : r ∣ a (3 * r - 1) := by
            rw [← dvd_pq r p hrodd hp4, mul_comm, ← hr]
            exact (Dvd.intro_left p hr.symm).trans hdvd
          exact h2 p r hp hrp hpbig hrbig hp4 hr4 hpr hpd hrd
      · set q := r.minFac with hqdef
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqlt : q < r := (Nat.not_prime_iff_minFac_lt (by omega)).1 hrp
        obtain ⟨u, hu⟩ : q ∣ r := Nat.minFac_dvd r
        have hrlt : r < t := by
          rw [hr]
          have := hp.two_le
          nlinarith
        have hqt : q ∣ t := ⟨p * u, by rw [hr, hu]; ring⟩
        have hqodd : Odd q := Odd.of_dvd_nat todd hqt
        have hq4 : q % 4 = 3 := by
          have := hs q hqt hq.one_lt (by omega)
          have := Nat.odd_iff.1 hqodd
          omega
        have hu1 : 1 < u := by
          by_contra hc
          have : u ≤ 1 := by omega
          have : q * u ≤ q * 1 := Nat.mul_le_mul_left _ this
          omega
        apply hs (p * q) ⟨u, by rw [hr, hu]; ring⟩
          (by have := hp.two_le; have := hq.two_le; nlinarith)
        · rw [hr, hu, ← mul_assoc]
          have := hp.two_le
          have := hq.two_le
          have : 0 < p * q := by positivity
          nlinarith
        · rw [mul_mod_four, hp4, hq4]

/-- The reduction. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a056921_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hodd hn1 hnp h5 hside hdvd
  obtain ⟨t, rfl⟩ := h5
  have ht5 : ¬ 5 ∣ t := by
    rintro ⟨w, hw⟩
    exact hside 25 (by decide) (by norm_num) (by norm_num) (by norm_num) ⟨w, by rw [hw]; ring⟩
  have htodd : Odd t := (Nat.odd_mul.1 hodd).2
  have ht1 : 1 < t := by
    rcases Nat.lt_or_ge 1 t with h | h
    · exact h
    · interval_cases t
      · simp at hn1
      · exact absurd Nat.prime_five hnp
  have ht4 : t % 4 = 1 := by
    have := Nat.odd_iff.1 htodd
    by_contra hc
    obtain ⟨v, rfl⟩ : ∃ v, t = 4 * v + 3 := ⟨t / 4, by omega⟩
    have h5d : 5 ∣ a (5 * (4 * v + 3) - 1) := (dvd_mul_right 5 _).trans hdvd
    have e : 5 * (4 * v + 3) - 1 = 14 + 4 * 5 * v := by omega
    rw [e, dvd_shift 5 v 14 (by decide)] at h5d
    exact not_dvd_a14 h5d
  have htd : t ∣ a (t - 1) := by
    have := (dvd_sd 5 t htodd (by norm_num)).1 ((dvd_mul_left t 5).trans hdvd)
    exact this
  refine descent h1 h2 h3 t ht4 ht1 ?_ htd
  intro m hm2 hm9 hm
  have hmodd : Odd m := Odd.of_dvd_nat htodd hm
  have hm5 : m ≠ 5 := by
    rintro rfl
    exact ht5 hm
  have hm3 : 3 ≤ m := by
    have := Nat.odd_iff.1 hmodd
    omega
  exact hside m hmodd hm3 hm9 hm5 (dvd_mul_of_dvd_right hm 5)

/-- A counterexample `t ≡ 1 (mod 4)` whose prime factors exceed 999 lifts to `5 t`. -/
lemma lift (t : ℕ) (h4 : t % 4 = 1) (ht1 : 1 < t) (hbig : ∀ r : ℕ, r.Prime → r ∣ t → 999 < r)
    (hd : t ∣ a (t - 1)) : ¬ OMA.R_oeis_a056921_R1_H2_R1.H1 := by
  intro hT
  have hsm := big_of_primes t hbig
  have todd : Odd t := Nat.odd_iff.2 (by omega)
  have h5t : ¬ 5 ∣ t := hsm 5 (by norm_num) (by norm_num)
  have hcop : Nat.Coprime 5 t := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5t
  apply hT (5 * t) (Nat.odd_mul.2 ⟨by decide, todd⟩) (by omega)
    (Nat.not_prime_mul (by norm_num) (by omega)) (dvd_mul_right 5 t)
  · intro m hmodd hm3 hm9 hm5 hm
    have hg : Nat.Coprime m t := by
      rw [Nat.coprime_comm, Nat.Coprime, ← Nat.dvd_one]
      by_contra hc
      have hg1 : Nat.gcd t m ≠ 1 := fun h => hc (by rw [h])
      have hgpos : 0 < Nat.gcd t m := Nat.gcd_pos_of_pos_left _ (by omega)
      have hgle : Nat.gcd t m ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right t m)
      exact hsm _ (by omega) (by omega) (Nat.gcd_dvd_left t m)
    have hm5' : m ∣ 5 := hg.dvd_of_dvd_mul_right hm
    have := Nat.le_of_dvd (by norm_num) hm5'
    interval_cases m <;> simp_all
  · apply hcop.mul_dvd_of_dvd_of_dvd
    · obtain ⟨v, rfl⟩ : ∃ v, t = 4 * v + 1 := ⟨t / 4, by omega⟩
      have e : 5 * (4 * v + 1) - 1 = 4 + 4 * 5 * v := by omega
      rw [e, dvd_shift 5 v 4 (by decide)]
      exact dvd_a4
    · rw [dvd_sd 5 t todd (by norm_num)]
      exact hd

/-- Each hypothesis follows from the target, so the target is equivalent to `H1 ∧ H2 ∧ H3`. -/
theorem converse : OMA.R_oeis_a056921_R1_H2_R1.H1 → H1 ∧ H2 ∧ H3 := by
  intro hT
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h9 h4 hd
    refine lift p h4 hp.one_lt ?_ hd hT
    intro r hr hrp
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrp]
    exact h9
  · intro p q hp hq hp9 hq9 hp4 hq4 hpq hpd hqd
    have hpodd : Odd p := Nat.odd_iff.2 (by omega)
    have hqodd : Odd q := Nat.odd_iff.2 (by omega)
    refine lift (p * q) (by rw [mul_mod_four, hp4, hq4]) (by nlinarith [hp.two_le, hq.two_le])
      ?_ ?_ hT
    · intro r hr hrd
      rcases (Nat.Prime.dvd_mul hr).1 hrd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 h]; exact hp9
      · rw [(Nat.prime_dvd_prime_iff_eq hr hq).1 h]; exact hq9
    · apply ((Nat.coprime_primes hp hq).2 hpq).mul_dvd_of_dvd_of_dvd
      · rw [dvd_pq p q hpodd hq4]; exact hpd
      · rw [mul_comm, dvd_pq q p hqodd hp4]; exact hqd
  · intro p hp h9 h4 hd
    refine lift (p ^ 2) (by rw [sq, mul_mod_four, h4]) (by nlinarith [hp.two_le]) ?_ hd hT
    intro r hr hrd
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrd)]
    exact h9

end OMA.R_oeis_a056921_R1_H2_R1_H1_R1

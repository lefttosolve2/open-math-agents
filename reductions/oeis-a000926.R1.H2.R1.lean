import OMAReductions.R_oeis_a000926_R1

/-!
T. D. Noe recorded the three surviving forms in OEIS A000926 (April 8, 2004).
The factorization test for `n + a²` is due to Grube (Kani, Idoneal Numbers
and some Generalizations, Proposition 17(a)).
Euler's representation with smallest entry one is equivalent to
`n + 1 = u * v` with `2 < u < v`. Factoring the odd part of `n + 1`
leaves three possible forms above the largest listed idoneal number.
The finite check below supplies ordered triples for every unlisted
positive value through 1848. For the square branch, a small divisor
of `p² - 1 + a²` yields a forbidden triple by factoring `n + a²`.
This rules out `p² ≡ 1` modulo 9 or 16 and every small prime modulus
admitting a nonzero square root of `1 - p²`. The 36 pairs in the square
sieve exclude every remaining base strictly between 43 and 10000.
-/

namespace OMA.R_oeis_a000926_R1_H2_R1

open OMA.S_oeis_a000926

private theorem small {n : ℕ} (hpos : 0 < n) (hn : n ≤ 1848)
    (hknown : n ∉ knownIdoneal) : ¬ IsIdoneal n := by
  have cert : ∀ i j : Fin 43, let n := 43 * i.val + j.val
      0 < n → n ∉ knownIdoneal →
        ∃ t ∈ ([(1,2), (1,3), (2,3), (1,4), (3,6), (2,6), (2,5), (3,4), (1,6),
          (2,9), (5,6), (4,7), (1,10), (3,8), (4,12), (1,12), (3,10), (4,9),
          (5,8), (6,7), (2,11), (4,19), (1,16), (6,11), (8,11), (1,18), (2,17),
          (5,14), (8,21), (17,20), (2,21), (3,14), (5,12), (5,18), (7,16),
          (9,10)] : List (ℕ × ℕ)),
          let a := t.1
          let b := t.2
          let c := (n - a * b) / (a + b)
          0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a := by
    decide +kernel
  have h := cert ⟨n / 43, by omega⟩ ⟨n % 43, by omega⟩
  dsimp only at h
  rw [Nat.div_add_mod] at h
  obtain ⟨⟨a, b⟩, _, ha, hab, hbc, heq⟩ := h hpos hknown
  exact OMA.R_oeis_a000926_R1.not_idoneal_of_rep ha hab hbc heq

private theorem no_factor_pair {n u v : ℕ} (hid : IsIdoneal n)
    (hu : 2 < u) (huv : u < v) (h : n + 1 = u * v) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 := ⟨u - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = b + 1 := ⟨v - 1, by omega⟩
  exact hid.2 ⟨1, a, b, by decide, by omega, by omega, by nlinarith⟩

private theorem no_small_divisor {p a q : ℕ} (hid : IsIdoneal (p ^ 2 - 1))
    (hqp : q < p) (ha : 0 < a) (haq : 2 * a < q) :
    ¬ q ∣ p ^ 2 - 1 + a ^ 2 := by
  rintro ⟨v, hv⟩
  have hvq : q < v := by
    by_contra! hvq
    have hle := Nat.mul_le_mul_left q hvq
    have hsq := Nat.pow_lt_pow_left hqp (by decide : 2 ≠ 0)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p ^ 2 by exact Nat.one_le_pow _ _ (by omega))]
  obtain ⟨b, rfl⟩ : ∃ b, q = a + b := ⟨q - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, v = a + c := ⟨v - a, by omega⟩
  exact hid.2 ⟨a, b, c, ha, by omega, by omega, by nlinarith⟩

private theorem prime_pair {t : ℕ} (ht : 2 ≤ t) (hc : ¬ t.Prime) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ t = p * q :=
  ⟨t.minFac, t / t.minFac, Nat.minFac_prime (by omega),
    Nat.minFac_le_div (by omega) hc, (Nat.mul_div_cancel' (Nat.minFac_dvd t)).symm⟩

private theorem surviving_square_base_ge_10000 {p : ℕ} (hp : p.Prime) (hbig : 43 < p)
    (h9 : p ^ 2 % 9 ≠ 1) (h16 : p ^ 2 % 16 ≠ 1)
    (hlocal : ∀ q a : ℕ, q.Prime → q < p → 0 < a → 2 * a < q → ¬ q ∣ p ^ 2 - 1 + a ^ 2) :
    10000 ≤ p := by
  let pairs : List (ℕ × ℕ) := [
    (3,1), (7,2), (5,1), (7,1), (11,3), (11,5), (13,2), (13,6), (17,6),
    (17,3), (17,4), (11,1), (13,1), (19,3), (19,2), (23,10), (19,7), (23,4),
    (47,9), (23,9), (23,11), (17,1), (29,8), (41,16), (47,18), (41,13),
    (29,9), (31,4), (37,11), (53,20), (23,1), (29,6), (31,1), (31,2),
    (31,5), (31,7)]
  have pairs_ok : ∀ t ∈ pairs, t.1.Prime ∧ 0 < t.2 ∧ 2 * t.2 < t.1 := by
    dsimp only [pairs]
    decide +kernel
  have cover : ∀ i j : Fin 100, let p := 100 * i.val + j.val
      43 < p → p % 2 = 1 → p ^ 2 % 9 ≠ 1 → p ^ 2 % 16 ≠ 1 →
      ∃ t ∈ pairs, t.1 < p ∧ (p ^ 2 - 1 + t.2 ^ 2) % t.1 = 0 := by
    dsimp only [pairs]
    decide +kernel
  by_contra! h
  have hc := cover ⟨p / 100, by omega⟩ ⟨p % 100, by omega⟩
  dsimp only at hc
  rw [Nat.div_add_mod] at hc
  obtain ⟨⟨q, a⟩, ht, hq, hr⟩ := hc hbig (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) h9 h16
  obtain ⟨hqprime, ha, haq⟩ := pairs_ok _ ht
  exact hlocal q a hqprime hq ha haq (Nat.dvd_of_mod_eq_zero hr)


def H1 : Prop := ∀ p : ℕ, p.Prime → 1849 < p → (p - 1) % 5 ≠ 1 →
    ¬ IsIdoneal (p - 1)

def H2 : Prop := ∀ p : ℕ, p.Prime → 10000 ≤ p →
    p ^ 2 % 9 ≠ 1 → p ^ 2 % 16 ≠ 1 →
    (∀ q a : ℕ, q.Prime → q < p → 0 < a → 2 * a < q → ¬ q ∣ p ^ 2 - 1 + a ^ 2) →
    ¬ IsIdoneal (p ^ 2 - 1)

def H3 : Prop := ∀ p : ℕ, p.Prime → 1849 < 2 * p → (2 * p - 1) % 5 ≠ 1 →
    ¬ IsIdoneal (2 * p - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000926_R1.H2 := by
  intro hprime hsquare hdouble n hpos hknown _ hfour _ hfive hid
  by_cases hn : n ≤ 1848
  · exact small hpos hn hknown hid
  have hmod : n % 5 ≠ 1 := by omega
  by_cases he : n % 2 = 0
  · by_cases hp : (n + 1).Prime
    · exact hprime (n + 1) hp (by omega) (by simpa using hmod) (by simpa using hid)
    obtain ⟨p, q, hp, hpq, hN⟩ := prime_pair (by omega : 2 ≤ n + 1) hp
    have hp3 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have : p = 2 := by omega
      subst p
      omega
    rcases hpq.eq_or_lt with rfl | hlt
    · have hs : n + 1 = p ^ 2 := by simpa [pow_two] using hN
      have hid' : IsIdoneal (p ^ 2 - 1) := by simpa [← hs] using hid
      have hp43 : 43 < p := by nlinarith
      have hlocal : ∀ q a : ℕ, q.Prime → q < p → 0 < a → 2 * a < q →
          ¬ q ∣ p ^ 2 - 1 + a ^ 2 := fun _ _ _ hq ha h2a => no_small_divisor hid' hq ha h2a
      have h9 : p ^ 2 % 9 ≠ 1 := by
        intro h9
        apply no_small_divisor hid' (q := 9) (a := 3) (by omega) (by decide) (by decide)
        apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num
        omega
      have h16 : p ^ 2 % 16 ≠ 1 := by
        intro h16
        apply no_small_divisor hid' (q := 16) (a := 4) (by omega) (by decide) (by decide)
        apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num
        omega
      exact hsquare p hp (surviving_square_base_ge_10000 hp hp43 h9 h16 hlocal) h9 h16 hlocal hid'
    · exact no_factor_pair hid hp3 hlt hN
  · let t := (n + 1) / 2
    have ht : n + 1 = 2 * t := by dsimp [t]; omega
    by_cases hp : t.Prime
    · exact hdouble t hp (by omega) (by simpa [← ht] using hmod) (by simpa [← ht] using hid)
    obtain ⟨p, q, hp, hpq, hN⟩ := prime_pair (by omega : 2 ≤ t) hp
    have hp3 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have : p = 2 := by omega
      subst p
      omega
    exact no_factor_pair hid hp3 (v := 2 * q) (by omega) (by rw [ht, hN]; ring)

end OMA.R_oeis_a000926_R1_H2_R1

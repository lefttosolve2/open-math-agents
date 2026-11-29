import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1
-- Credit: @Jakeybakeypants
-- The four-prime core p^(2a) r^(2b) s^(2c) q^n, split by its smallest prime.
-- Write rho(x, e) = sigma (x^e) / (x^e + 1) < x / (x - 1); the equation says the four
-- ratios multiply to 10 / 7.
-- * 7 divides the right side and never divides x^(2a) + 1 (minus one is not a square
--   mod 7), so 7 divides q^n + 1; as n is odd, q is 3, 5 or 6 mod 7. So q is 5 or q >= 13.
-- * If q >= 13 and p >= 11 the product is below (11/10)(13/12)(17/16)(13/12) < 10/7.
--   So q = 5 (H1), or p = 5 (H2), or p = 7.
-- * If q = 5 and p >= 23 the product is below (5/4)(23/22)(29/28)(31/30) < 10/7, so H1
--   has p <= 19.
-- * If p = 7 and r > 11 then r, s, q are three different primes >= 13 and the product is
--   below (7/6)(13/12)(17/16)(19/18) < 10/7; so r = 11 (H3).
-- All three leaves are finite: an exact search over the sizes of the four ratios
-- (exponent two, four, ... or a tail) closes every branch, with about 40 cases for H3
-- and a few hundred each for H1 and H2.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

open scoped ArithmeticFunction.sigma

/-- Closed form of the divisor sum of a prime power. -/
private theorem geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

/-- The ratio `σ (p ^ a) / (p ^ a + 1)` is below `(c + 1) / c` as soon as `c + 1 ≤ p`. -/
private theorem upc {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : c + 1 ≤ p) :
    c * σ 1 (p ^ a) < (c + 1) * (p ^ a + 1) := by
  have h := geo hp a
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at h
  have hm : 0 < m := by
    have := hp.two_le
    omega
  have hcm : c ≤ m := by omega
  generalize σ 1 ((m + 1) ^ a) = S at h ⊢
  generalize (m + 1) ^ a = x at h ⊢
  refine Nat.lt_of_mul_lt_mul_left (a := m) ?_
  have e1 : m * (c * S) + c = c * ((m + 1) * x) := by
    rw [← h]
    ring
  nlinarith [Nat.mul_le_mul_right x hcm]

/-- Four upper bounds on the ratios whose product is at most `10 / 7` contradict the
equation. -/
private theorem size {S1 S2 S3 S4 X1 X2 X3 X4 c1 c2 c3 c4 d1 d2 d3 d4 : ℕ}
    (h : 7 * (S1 * S2 * S3 * S4) = 10 * (X1 * X2 * X3 * X4))
    (h1 : c1 * S1 < d1 * X1) (h2 : c2 * S2 < d2 * X2) (h3 : c3 * S3 < d3 * X3)
    (h4 : c4 * S4 < d4 * X4)
    (hc : 7 * (d1 * d2 * d3 * d4) ≤ 10 * (c1 * c2 * c3 * c4)) : False := by
  have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3) h4
  have e1 : 7 * (c1 * S1 * (c2 * S2) * (c3 * S3) * (c4 * S4)) =
      10 * (c1 * c2 * c3 * c4) * (X1 * X2 * X3 * X4) := by
    calc 7 * (c1 * S1 * (c2 * S2) * (c3 * S3) * (c4 * S4))
        = c1 * c2 * c3 * c4 * (7 * (S1 * S2 * S3 * S4)) := by ring
      _ = 10 * (c1 * c2 * c3 * c4) * (X1 * X2 * X3 * X4) := by
        rw [h]
        ring
  have e2 : 7 * (d1 * X1 * (d2 * X2) * (d3 * X3) * (d4 * X4)) =
      7 * (d1 * d2 * d3 * d4) * (X1 * X2 * X3 * X4) := by ring
  have e3 := Nat.mul_le_mul_right (X1 * X2 * X3 * X4) hc
  omega

/-- The gaps between consecutive primes from `5` to `31`. -/
private theorem g7 {x : ℕ} (hx : x.Prime) (h : 6 ≤ x) : 7 ≤ x := by
  by_contra hlt
  have hu : x ≤ 6 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g11 {x : ℕ} (hx : x.Prime) (h : 8 ≤ x) : 11 ≤ x := by
  by_contra hlt
  have hu : x ≤ 10 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g13 {x : ℕ} (hx : x.Prime) (h : 12 ≤ x) : 13 ≤ x := by
  by_contra hlt
  have hu : x ≤ 12 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g17 {x : ℕ} (hx : x.Prime) (h : 14 ≤ x) : 17 ≤ x := by
  by_contra hlt
  have hu : x ≤ 16 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g19 {x : ℕ} (hx : x.Prime) (h : 18 ≤ x) : 19 ≤ x := by
  by_contra hlt
  have hu : x ≤ 18 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g23 {x : ℕ} (hx : x.Prime) (h : 20 ≤ x) : 23 ≤ x := by
  by_contra hlt
  have hu : x ≤ 22 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g29 {x : ℕ} (hx : x.Prime) (h : 24 ≤ x) : 29 ≤ x := by
  by_contra hlt
  have hu : x ≤ 28 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

private theorem g31 {x : ℕ} (hx : x.Prime) (h : 30 ≤ x) : 31 ≤ x := by
  by_contra hlt
  have hu : x ≤ 30 := by omega
  interval_cases x <;> exact absurd hx (by norm_num)

/-- Minus one is not a square mod `7`. -/
private theorem no7 (x a : ℕ) : ¬ 7 ∣ x ^ (2 * a) + 1 := by
  intro h
  rw [pow_mul'] at h
  generalize x ^ a = y at h
  have h1 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.pow_mod] at h1
  have hy := Nat.mod_lt y (show 0 < 7 by norm_num)
  generalize y % 7 = z at h1 hy
  interval_cases z <;> simp at h1

/-- If `7` divides `q ^ n + 1` with `n` odd then `q` is not a square mod `7`. -/
private theorem q7 {q n : ℕ} (hn : n % 2 = 1) (h : 7 ∣ q ^ n + 1) :
    q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [pow_succ, pow_mul'] at h
  generalize q ^ m = y at h
  have h1 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at h1
  have hy := Nat.mod_lt y (show 0 < 7 by norm_num)
  have hq := Nat.mod_lt q (show 0 < 7 by norm_num)
  generalize y % 7 = z at h1 hy
  generalize q % 7 = w at h1 hq ⊢
  interval_cases w <;> interval_cases z <;> simp at h1 ⊢

def H1 : Prop := ∀ p r s a b c n : ℕ, p.Prime → r.Prime → s.Prime → 7 ≤ p → p ≤ 19 →
  p < r → r < s → a ≠ 0 → b ≠ 0 → c ≠ 0 → n % 64 = 31 →
  7 * (σ 1 (p^(2*a)) * σ 1 (r^(2*b)) * σ 1 (s^(2*c)) * σ 1 (5^n)) ≠
    10 * ((p^(2*a)+1) * (r^(2*b)+1) * (s^(2*c)+1) * (5^n+1))

def H2 : Prop := ∀ r s q a b c n : ℕ, r.Prime → s.Prime → q.Prime → 7 ≤ r → r < s →
  13 ≤ q → (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) → q ≠ r → q ≠ s → a ≠ 0 → b ≠ 0 → c ≠ 0 →
  n % 64 = 31 →
  7 * (σ 1 (5^(2*a)) * σ 1 (r^(2*b)) * σ 1 (s^(2*c)) * σ 1 (q^n)) ≠
    10 * ((5^(2*a)+1) * (r^(2*b)+1) * (s^(2*c)+1) * (q^n+1))

def H3 : Prop := ∀ s q a b c n : ℕ, s.Prime → q.Prime → 13 ≤ s → 13 ≤ q →
  (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) → q ≠ s → a ≠ 0 → b ≠ 0 → c ≠ 0 → n % 64 = 31 →
  7 * (σ 1 (7^(2*a)) * σ 1 (11^(2*b)) * σ 1 (s^(2*c)) * σ 1 (q^n)) ≠
    10 * ((7^(2*a)+1) * (11^(2*b)+1) * (s^(2*c)+1) * (q^n+1))

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 p r s q a b c n hp hr hs hq hp5 hpr hrs hq5 hqp hqr hqs ha hb hc hn heq
  have h7 : 7 ∣ q ^ n + 1 := by
    have p7 : Nat.Prime 7 := by norm_num
    have hd := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 7 10)
      (Dvd.intro _ heq)
    rcases p7.dvd_mul.1 hd with hd | hd
    · rcases p7.dvd_mul.1 hd with hd | hd
      · rcases p7.dvd_mul.1 hd with hd | hd
        · exact absurd hd (no7 p a)
        · exact absurd hd (no7 r b)
      · exact absurd hd (no7 s c)
    · exact hd
  have hq7 := q7 (by omega) h7
  by_cases hq5e : q = 5
  · subst hq5e
    refine h1 p r s a b c n hp hr hs (g7 hp (by omega)) ?_ hpr hrs ha hb hc hn heq
    by_contra hp19
    have hp23 : 23 ≤ p := g23 hp (by omega)
    have hr29 : 29 ≤ r := g29 hr (by omega)
    have hs31 : 31 ≤ s := g31 hs (by omega)
    exact size heq (upc hp _ (c := 22) hp23) (upc hr _ (c := 28) hr29)
      (upc hs _ (c := 30) hs31) (upc hq _ (c := 4) (by omega)) (by norm_num)
  · have hq7a : 7 ≤ q := g7 hq (by omega)
    have hq11 : 11 ≤ q := g11 hq (by omega)
    have hq13 : 13 ≤ q := g13 hq (by omega)
    have hp57 : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
      rcases Nat.lt_or_ge p 6 with h | h
      · left
        omega
      · have h7p := g7 hp h
        rcases Nat.lt_or_ge p 8 with h8 | h8
        · right
          left
          omega
        · right
          right
          exact g11 hp h8
    rcases hp57 with rfl | rfl | hp11
    · exact h2 r s q a b c n hr hs hq (g7 hr (by omega)) hrs hq13 hq7 hqr hqs ha hb hc hn heq
    · have hr11a : 11 ≤ r := g11 hr (by omega)
      have hr11 : r = 11 := by
        by_contra hne
        have hr13 : 13 ≤ r := g13 hr (by omega)
        have hs17 : 17 ≤ s := g17 hs (by omega)
        rcases (show q < r ∨ (r < q ∧ q < s) ∨ s < q by omega) with hlt | ⟨hlt, hlt2⟩ | hlt
        · have hr17 : 17 ≤ r := g17 hr (by omega)
          have hs19 : 19 ≤ s := g19 hs (by omega)
          exact size heq (upc hp _ (c := 6) (by omega)) (upc hr _ (c := 16) hr17)
            (upc hs _ (c := 18) hs19) (upc hq _ (c := 12) hq13) (by norm_num)
        · have hq17 : 17 ≤ q := g17 hq (by omega)
          have hs19 : 19 ≤ s := g19 hs (by omega)
          exact size heq (upc hp _ (c := 6) (by omega)) (upc hr _ (c := 12) hr13)
            (upc hs _ (c := 18) hs19) (upc hq _ (c := 16) hq17) (by norm_num)
        · have hq19 : 19 ≤ q := g19 hq (by omega)
          exact size heq (upc hp _ (c := 6) (by omega)) (upc hr _ (c := 12) hr13)
            (upc hs _ (c := 16) hs17) (upc hq _ (c := 18) hq19) (by norm_num)
      subst hr11
      exact h3 s q a b c n hs hq (g13 hs (by omega)) hq13 hq7 hqs ha hb hc hn heq
    · have hr13 : 13 ≤ r := g13 hr (by omega)
      have hs17 : 17 ≤ s := g17 hs (by omega)
      exact size heq (upc hp _ (c := 10) hp11) (upc hr _ (c := 12) hr13)
        (upc hs _ (c := 16) hs17) (upc hq _ (c := 12) hq13) (by norm_num)

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

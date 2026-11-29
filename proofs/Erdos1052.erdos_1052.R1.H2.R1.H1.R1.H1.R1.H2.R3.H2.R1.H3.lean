import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2.R1.H3: hypothesis H3 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2.R1

/-!
A four-factor split of `2 ^ (s * m) + 1` with three factors just above a power of two.

Step H3 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2.R1`: for `8 ≤ s` and `m` odd, not `1`, not a
prime power and not a product of two distinct primes, the number `2 ^ (s * m) + 1` is a product `U * V * W * T` of
four numbers, each within the factor `33 / 32` of a power of two, with `U`, `V`, `W` strictly above their powers.
The hypothesis that `2 ^ (s * m) + 1` is squarefree is not used.

Construction. Put `x = 2 ^ s ≥ 256` and `A j = x ^ j + 1`. Such an `m` has primes `p ≠ q` and a prime `r ≠ q`
(`r = p` is allowed) with `p * q * r ∣ m` (`exists_three`). Take

* `U = A 1`,
* `V = A (p q) * A 1 / (A p * A q)`,
* `W = A (p q r) * A p / (A (p q) * A (p r))`,
* `T = (A m / A (p q r)) * (A (p r) / A p) * (A p / A 1) * (A q / A 1)`.

Why these are integers with product `A m`. For odd exponents, a common divisor of `A c` and `A d` divides
`A (gcd c d)`: modulo such a divisor `x ^ c = x ^ d = -1`, so `x ^ (2 gcd) = 1`, and `x ^ gcd = x ^ c = -1` because
`c / gcd` is odd (`pow_gcd_eq_neg_one`, `dvd_pow_gcd_add_one`). Hence `A c * A d = gcd * lcm` divides
`A (gcd c d) * A l` for every odd common multiple `l` (`mul_dvd_mul_of_odd`). This is used for `(c, d) = (p, q)`
with gcd `1`, and for `(c, d) = (p q, p r)` with gcd `p`; the cofactors are then cancelled (`split_x`).

Sizes. From `W * (A c * A d) = A l * A g` with `1 ≤ g < c, d` and `e + c + d = l + g` one gets
`x ^ e < W` and `128 * W ≤ 129 * x ^ e` (`size_core`, `size_bounds`): the quotient is
`x ^ e * (1 + x ^ (-g)) * (1 + x ^ (-l)) / ((1 + x ^ (-c)) * (1 + x ^ (-d)))`. So `U`, `V`, `W` lie strictly above
`x ^ 1`, `x ^ eV`, `x ^ eW` and within `129 / 128` of them, and the complement `T` lies within
`[31 / 32, 33 / 32]` of `x ^ (m - 1 - eV - eW)` because `31 * 129 ^ 3 ≤ 32 * 128 ^ 3` (`T_bounds`).
-/

namespace OMA.S36_four_factor_split

/-- If `c = g * k` with `k` odd and `y ^ (2 * g) = 1`, then `y ^ c = y ^ g`. -/
theorem pow_eq_of_odd_mul {R : Type*} [Monoid R] (y : R) {c g k : ℕ} (hk : c = g * k) (hodd : Odd k)
    (s3 : y ^ (2 * g) = 1) : y ^ c = y ^ g := by
  obtain ⟨j, rfl⟩ := hodd
  subst hk
  rw [show g * (2 * j + 1) = 2 * g * j + g by ring, pow_add, pow_mul, s3, one_pow, one_mul]

/-- In a commutative ring, `y ^ c = -1` and `y ^ d = -1` with `c` odd give `y ^ gcd c d = -1`. -/
theorem pow_gcd_eq_neg_one {R : Type*} [CommRing R] (y : R) {c d : ℕ} (hc : Odd c)
    (e1 : y ^ c = -1) (e2 : y ^ d = -1) : y ^ Nat.gcd c d = -1 := by
  have s1 : y ^ (2 * c) = 1 := by rw [pow_mul', e1, neg_one_sq]
  have s2 : y ^ (2 * d) = 1 := by rw [pow_mul', e2, neg_one_sq]
  have s3 : y ^ (2 * Nat.gcd c d) = 1 := by
    have h1 := orderOf_dvd_of_pow_eq_one s1
    have h2 := orderOf_dvd_of_pow_eq_one s2
    have h3 := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left] at h3
    exact orderOf_dvd_iff_pow_eq_one.mp h3
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left c d
  have hkodd : Odd k := by
    have h : Odd (Nat.gcd c d * k) := by
      rw [← hk]
      exact hc
    exact (Nat.odd_mul.mp h).2
  exact (pow_eq_of_odd_mul y hk hkodd s3).symm.trans e1

/-- A common divisor of `x ^ c + 1` and `x ^ d + 1` (`c` odd) divides `x ^ gcd c d + 1`. -/
theorem dvd_pow_gcd_add_one {x c d t : ℕ} (hc : Odd c) (h1 : t ∣ x ^ c + 1)
    (h2 : t ∣ x ^ d + 1) : t ∣ x ^ Nat.gcd c d + 1 := by
  have e1 : (x : ZMod t) ^ c = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ c + 1) t).mpr h1
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have e2 : (x : ZMod t) ^ d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ d + 1) t).mpr h2
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have e3 := pow_gcd_eq_neg_one (x : ZMod t) hc e1 e2
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [e3]
  exact neg_add_cancel 1

/-- `x ^ c + 1` divides `x ^ l + 1` when `c ∣ l` and `l` is odd. -/
theorem pow_add_one_dvd (x : ℕ) {c l : ℕ} (hcl : c ∣ l) (hl : Odd l) : x ^ c + 1 ∣ x ^ l + 1 := by
  obtain ⟨k, rfl⟩ := hcl
  have hk : Odd k := (Nat.odd_mul.mp hl).2
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ c) 1 hk
  rwa [one_pow, ← pow_mul] at h

/-- For `l` odd, `c ∣ l`, `d ∣ l` and `g = gcd c d`: `(x ^ c + 1) * (x ^ d + 1)` divides
`(x ^ l + 1) * (x ^ g + 1)`. -/
theorem mul_dvd_mul_of_odd (x : ℕ) {c d l g : ℕ} (hl : Odd l) (hcl : c ∣ l) (hdl : d ∣ l)
    (hg : Nat.gcd c d = g) : (x ^ c + 1) * (x ^ d + 1) ∣ (x ^ l + 1) * (x ^ g + 1) := by
  subst hg
  have hc : Odd c := Odd.of_dvd_nat hl hcl
  have h3 : Nat.gcd (x ^ c + 1) (x ^ d + 1) ∣ x ^ Nat.gcd c d + 1 :=
    dvd_pow_gcd_add_one hc (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h4 : Nat.lcm (x ^ c + 1) (x ^ d + 1) ∣ x ^ l + 1 :=
    Nat.lcm_dvd (pow_add_one_dvd x hcl hl) (pow_add_one_dvd x hdl hl)
  have h5 := Nat.mul_dvd_mul h4 h3
  rwa [mul_comm (Nat.lcm _ _), Nat.gcd_mul_lcm] at h5

/-- The arithmetic behind the size of a quotient `W = (L + 1) * (G + 1) / ((B + 1) * (C + 1))`. -/
theorem size_core {a B C L G W x : ℕ} (hx : 256 ≤ x) (hBC : a * B * C = L * G)
    (h1 : x * (a * B) ≤ L) (h2 : x * (a * C) ≤ L) (h3 : x * a ≤ L) (h4 : x * G ≤ L) (hG : x ≤ G)
    (hW : W * ((B + 1) * (C + 1)) = (L + 1) * (G + 1)) : a < W ∧ 128 * W ≤ 129 * a := by
  have k1 : 256 * (a * B) ≤ L := (Nat.mul_le_mul_right _ hx).trans h1
  have k2 : 256 * (a * C) ≤ L := (Nat.mul_le_mul_right _ hx).trans h2
  have k3 : 256 * a ≤ L := (Nat.mul_le_mul_right _ hx).trans h3
  have k4 : 256 * G ≤ L := (Nat.mul_le_mul_right _ hx).trans h4
  have k5 : 256 ≤ G := hx.trans hG
  have k6 : L * 256 ≤ L * G := Nat.mul_le_mul_left L k5
  have expW : W * ((B + 1) * (C + 1)) = L * G + L + G + 1 := by
    rw [hW]
    ring
  constructor
  · by_contra hlt
    have hle : W ≤ a := Nat.le_of_not_lt hlt
    have h := Nat.mul_le_mul_right ((B + 1) * (C + 1)) hle
    have expa : a * ((B + 1) * (C + 1)) = a * B * C + a * B + a * C + a := by ring
    rw [expW, expa, hBC] at h
    omega
  · by_contra hlt
    have hlt' : 129 * a + 1 ≤ 128 * W := by omega
    have h := Nat.mul_le_mul_right ((B + 1) * (C + 1)) hlt'
    have expa : (129 * a + 1) * ((B + 1) * (C + 1)) =
        129 * (a * B * C) + (129 * (a * B) + 129 * (a * C) + 129 * a + B * C + B + C + 1) := by ring
    have expw : 128 * W * ((B + 1) * (C + 1)) = 128 * (W * ((B + 1) * (C + 1))) := by ring
    rw [expa, expw, expW, hBC] at h
    omega

/-- The quotient `W = (x ^ l + 1) * (x ^ g + 1) / ((x ^ c + 1) * (x ^ d + 1))` with `1 ≤ g < c, d` and
`e + c + d = l + g` lies strictly above `x ^ e` and within the factor `129 / 128` of it. -/
theorem size_bounds {x c d l g e W : ℕ} (hx : 256 ≤ x) (hg1 : 1 ≤ g) (hgc : g < c) (hgd : g < d)
    (he : e + c + d = l + g)
    (hW : W * ((x ^ c + 1) * (x ^ d + 1)) = (x ^ l + 1) * (x ^ g + 1)) :
    x ^ e < W ∧ 128 * W ≤ 129 * x ^ e := by
  have hx0 : 0 < x := by omega
  have hBC : x ^ e * x ^ c * x ^ d = x ^ l * x ^ g := by
    rw [← pow_add, ← pow_add, ← pow_add, he]
  have h1 : x * (x ^ e * x ^ c) ≤ x ^ l := by
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right hx0 (by omega)
  have h2 : x * (x ^ e * x ^ d) ≤ x ^ l := by
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right hx0 (by omega)
  have h3 : x * x ^ e ≤ x ^ l := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hx0 (by omega)
  have h4 : x * x ^ g ≤ x ^ l := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hx0 (by omega)
  have hG : x ≤ x ^ g := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ g := Nat.pow_le_pow_right hx0 hg1
  exact size_core hx hBC h1 h2 h3 h4 hG hW

/-- The exponent of a quotient of the kind above. -/
theorem exp_witness {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : ∃ e, e + p + q = p * q + 1 := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
  exact ⟨p' * q' + p' + q' + 1, by ring⟩

/-- The three exponents together stay below `m`. -/
theorem exp_le {PQ PR L E eV p q m : ℕ} (h1 : eV + p + q = PQ + 1) (h2 : E + PQ + PR = L + p)
    (h3 : L ≤ m) (h4 : 2 ≤ q) : 1 + eV + E ≤ m := by
  omega

/-- The complement `T` of three factors whose product `P` is close to `x ^ D` from above
(`2097152 = 128 ^ 3`, `2146689 = 129 ^ 3`). -/
theorem T_bounds {a Dd Mm P T : ℕ} (f1 : Mm = Dd * a) (f2 : Dd < P)
    (f3 : 2097152 * P ≤ 2146689 * Dd) (f4 : P * T = Mm + 1) (f5 : 256 ≤ Mm) :
    31 * a ≤ 32 * T ∧ 32 * T ≤ 33 * a := by
  constructor
  · by_contra h
    have h' : 32 * T < 31 * a := Nat.lt_of_not_le h
    have h2 := Nat.mul_le_mul h'.le f3
    have e1 : 32 * T * (2097152 * P) = 67108864 * (P * T) := by ring
    have e2 : 31 * a * (2146689 * Dd) = 66547359 * (Dd * a) := by ring
    rw [e1, e2, f4, ← f1] at h2
    omega
  · by_contra h
    have h' : 33 * a < 32 * T := Nat.lt_of_not_le h
    have h2 := Nat.mul_lt_mul'' h' f2
    have e1 : 33 * a * Dd = 33 * (Dd * a) := by ring
    have e2 : 32 * T * P = 32 * (P * T) := by ring
    rw [e1, e2, f4, ← f1] at h2
    omega

/-- The split for a general base `x ≥ 256`: with primes `p ≠ q` and a prime `r ≠ q` such that
`p * q * r ∣ m`, `m` odd, the number `x ^ m + 1` is `U * V * W * T` with
`U = x + 1`, `V = (x ^ (p q) + 1) (x + 1) / ((x ^ p + 1) (x ^ q + 1))`,
`W = (x ^ (p q r) + 1) (x ^ p + 1) / ((x ^ (p q) + 1) (x ^ (p r) + 1))`. -/
theorem split_x {x m p q r : ℕ} (hx : 256 ≤ x) (hm : Odd m) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hrq : r ≠ q) (hl : p * q * r ∣ m) :
    ∃ U V W T eU eV eW eT : ℕ, U * (V * (W * T)) = x ^ m + 1 ∧
      31 * x ^ eU ≤ 32 * U ∧ 32 * U ≤ 33 * x ^ eU ∧
      31 * x ^ eV ≤ 32 * V ∧ 32 * V ≤ 33 * x ^ eV ∧
      31 * x ^ eW ≤ 32 * W ∧ 32 * W ≤ 33 * x ^ eW ∧
      31 * x ^ eT ≤ 32 * T ∧ 32 * T ≤ 33 * x ^ eT ∧
      x ^ eU < U ∧ x ^ eV < V ∧ x ^ eW < W := by
  have hlodd : Odd (p * q * r) := Odd.of_dvd_nat hm hl
  have hpqodd : Odd (p * q) := Odd.of_dvd_nat hlodd (dvd_mul_right _ _)
  have hpodd : Odd p := Odd.of_dvd_nat hpqodd (dvd_mul_right _ _)
  have hqodd : Odd q := Odd.of_dvd_nat hpqodd (dvd_mul_left _ _)
  have hprdvd : p * r ∣ p * q * r := ⟨q, by ring⟩
  have hprodd : Odd (p * r) := Odd.of_dvd_nat hlodd hprdvd
  have hg1 : Nat.gcd p q = 1 := Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hp hq).mpr hpq)
  have hg2 : Nat.gcd (p * q) (p * r) = p := by
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hq hr).mpr (Ne.symm hrq)), mul_one]
  -- the two quotients and the cofactors
  obtain ⟨V, hV⟩ := mul_dvd_mul_of_odd x hpqodd (dvd_mul_right p q) (dvd_mul_left q p) hg1
  obtain ⟨W, hW⟩ := mul_dvd_mul_of_odd x hlodd (dvd_mul_right (p * q) r) hprdvd hg2
  obtain ⟨ap, hap⟩ := pow_add_one_dvd x (one_dvd p) hpodd
  obtain ⟨aq, haq⟩ := pow_add_one_dvd x (one_dvd q) hqodd
  obtain ⟨β, hβ⟩ := pow_add_one_dvd x (dvd_mul_right p r) hprodd
  obtain ⟨γ, hγ⟩ := pow_add_one_dvd x hl hm
  have e1 : x ^ (p * q) + 1 = (x ^ 1 + 1) * (V * (ap * aq)) := by
    have h0 : 0 < x ^ 1 + 1 := Nat.succ_pos _
    have h : (x ^ (p * q) + 1) * (x ^ 1 + 1) = (x ^ 1 + 1) * (V * (ap * aq)) * (x ^ 1 + 1) := by
      rw [hV, hap, haq]
      ring
    exact Nat.eq_of_mul_eq_mul_right h0 h
  have e2 : x ^ (p * q * r) + 1 = (x ^ (p * q) + 1) * (β * W) := by
    have h0 : 0 < x ^ p + 1 := Nat.succ_pos _
    have h : (x ^ (p * q * r) + 1) * (x ^ p + 1) = (x ^ (p * q) + 1) * (β * W) * (x ^ p + 1) := by
      rw [hW, hβ]
      ring
    exact Nat.eq_of_mul_eq_mul_right h0 h
  have e3 : (x ^ 1 + 1) * (V * (W * (ap * aq * β * γ))) = x ^ m + 1 := by
    rw [hγ, e2, e1]
    ring
  -- the sizes of V and W
  obtain ⟨eV, heV⟩ := exp_witness hp.two_le hq.two_le
  obtain ⟨eW', heW'⟩ := exp_witness hq.two_le hr.two_le
  have heW : p * eW' + p * q + p * r = p * q * r + p := by
    rw [← Nat.mul_add, ← Nat.mul_add, heW']
    ring
  have hV' : V * ((x ^ p + 1) * (x ^ q + 1)) = (x ^ (p * q) + 1) * (x ^ 1 + 1) := by
    rw [hV]
    ring
  have hW' : W * ((x ^ (p * q) + 1) * (x ^ (p * r) + 1)) = (x ^ (p * q * r) + 1) * (x ^ p + 1) := by
    rw [hW]
    ring
  obtain ⟨sV, sV2⟩ := size_bounds hx (le_refl 1) hp.one_lt hq.one_lt heV hV'
  have hpc : p < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hpd : p < p * r := by nlinarith [hp.two_le, hr.two_le]
  obtain ⟨sW, sW2⟩ := size_bounds hx hp.one_lt.le hpc hpd heW hW'
  -- the complement
  have hDm : 1 + eV + p * eW' ≤ m := exp_le heV heW (Nat.le_of_dvd hm.pos hl) hq.two_le
  obtain ⟨eT, heT⟩ := Nat.exists_eq_add_of_le hDm
  have f1 : x ^ m = x ^ (1 + eV + p * eW') * x ^ eT := by
    rw [← pow_add, ← heT]
  have f2 : x ^ (1 + eV + p * eW') < (x ^ 1 + 1) * V * W := by
    rw [pow_add, pow_add]
    exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.lt_add_one _) sV) sW
  have f3 : 2097152 * ((x ^ 1 + 1) * V * W) ≤ 2146689 * x ^ (1 + eV + p * eW') := by
    have sU2 : 128 * (x ^ 1 + 1) ≤ 129 * x ^ 1 := by
      rw [pow_one]
      omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul sU2 sV2) sW2
    rw [pow_add, pow_add]
    calc 2097152 * ((x ^ 1 + 1) * V * W) = 128 * (x ^ 1 + 1) * (128 * V) * (128 * W) := by ring
      _ ≤ 129 * x ^ 1 * (129 * x ^ eV) * (129 * x ^ (p * eW')) := h
      _ = 2146689 * (x ^ 1 * x ^ eV * x ^ (p * eW')) := by ring
  have f4 : (x ^ 1 + 1) * V * W * (ap * aq * β * γ) = x ^ m + 1 := by
    rw [← e3]
    ring
  have f5 : 256 ≤ x ^ m := by
    calc 256 ≤ x := hx
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ m := Nat.pow_le_pow_right (by omega) hm.pos
  obtain ⟨t1, t2⟩ := T_bounds f1 f2 f3 f4 f5
  refine ⟨x ^ 1 + 1, V, W, ap * aq * β * γ, 1, eV, p * eW', eT, e3, ?_, ?_, ?_, ?_, ?_, ?_, t1, t2,
    Nat.lt_add_one _, sV, sW⟩
  · omega
  · rw [pow_one]
    omega
  · omega
  · omega
  · omega
  · omega

/-- An odd `m` that is not `1`, not a prime power and not a product of two distinct primes has primes
`p ≠ q` and a prime `r ≠ q` with `p * q * r ∣ m`. -/
theorem exists_three {m : ℕ} (hm : Odd m)
    (hnot : ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q))) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ r ≠ q ∧ p * q * r ∣ m := by
  have hm1 : m ≠ 1 := fun h => hnot (Or.inl h)
  have hm0 : m ≠ 0 := hm.pos.ne'
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hpodd : Odd p := Odd.of_dvd_nat hm hpm
  obtain ⟨k, m', hpm', hmk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hm'1 : m' ≠ 1 := by
    rintro rfl
    exact hnot (Or.inr (Or.inl ⟨p, k, hp, hpodd, by rw [hmk, mul_one]⟩))
  obtain ⟨q, hq, hqm'⟩ := Nat.exists_prime_and_dvd hm'1
  have hpq : p ≠ q := by
    rintro rfl
    exact hpm' hqm'
  have hqm : q ∣ m := by
    rw [hmk]
    exact Dvd.dvd.mul_left hqm' _
  have hqodd : Odd q := Odd.of_dvd_nat hm hqm
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hnot (Or.inr (Or.inr ⟨p, q, hp, hq, hpodd, hqodd, hpq, by rw [ht, mul_one]⟩))
  obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht1
  obtain ⟨u, hu⟩ := hrt
  by_cases hrq : r = q
  · refine ⟨q, p, r, hq, hp, hr, hpq.symm, ?_, ⟨u, ?_⟩⟩
    · rw [hrq]
      exact hpq.symm
    · rw [ht, hu]
      ring
  · refine ⟨p, q, r, hp, hq, hr, hpq, hrq, ⟨u, ?_⟩⟩
    rw [ht, hu]
    ring

end OMA.S36_four_factor_split

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R1.H3 := by
  intro s m hs hm _ hnot
  obtain ⟨p, q, r, hp, hq, hr, hpq, hrq, hl⟩ := OMA.S36_four_factor_split.exists_three hm hnot
  have hx : 256 ≤ 2 ^ s := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  obtain ⟨U, V, W, T, eU, eV, eW, eT, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    OMA.S36_four_factor_split.split_x hx hm hp hq hr hpq hrq hl
  refine ⟨U, V, W, T, s * eU, s * eV, s * eW, s * eT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [pow_mul] <;> assumption

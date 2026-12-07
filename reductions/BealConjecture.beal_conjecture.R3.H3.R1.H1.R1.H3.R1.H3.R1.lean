import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1

-- Credit: @Cylonyx

/-!
The repeated exponents three and five lead to explicit cofactor identities.
The quintic identity also gives a congruence modulo the square of the linear
factor. In the larger-prime case a strict three-base product bound follows
from the powered summand bounds.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

private theorem base_product_bound {u v C p r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hp : 7 ≤ p) (hr : 7 ≤ r)
    (he : u ^ p + v ^ p = C ^ r) : (u * v * C) ^ 2 < C ^ r := by
  have huPow : u ^ p < C ^ r := by
    have := pow_pos hv p
    omega
  have hvPow : v ^ p < C ^ r := by
    have := pow_pos hu p
    omega
  have hprod : (u * v * C) ^ p < C ^ (r + r + p) := by
    rw [mul_pow (u * v), mul_pow u, pow_add C (r + r) p, pow_add C r r]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt huPow hvPow) (pow_pos hC p)
  have hExp : (r + r + p) * 2 ≤ r * p := by
    have hA : 7 * (p - 4) ≤ r * (p - 4) := Nat.mul_le_mul_right _ hr
    have hFactor : r * p = r * (p - 4) + r * 4 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 4 ≤ p)]
    omega
  apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    ((u * v * C) ^ 2) ^ p = ((u * v * C) ^ p) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ (r + r + p)) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ ((r + r + p) * 2) := (pow_mul _ _ _).symm
    _ ≤ C ^ (r * p) := Nat.pow_le_pow_right hC hExp
    _ = (C ^ r) ^ p := pow_mul _ _ _

private theorem cubic_norm {a b Q : ℕ} (hd : 0 < a + b)
    (h : (a + b) * Q = a ^ 3 + b ^ 3) :
    4 * (Q : ℤ) = ((a : ℤ) + b) ^ 2 + 3 * ((a : ℤ) - b) ^ 2 := by
  have hZ : ((a : ℤ) + b) * (Q : ℤ) = (a : ℤ) ^ 3 + (b : ℤ) ^ 3 := by
    exact_mod_cast h
  have hdZ : (a : ℤ) + b ≠ 0 := by exact_mod_cast hd.ne'
  apply mul_left_cancel₀ hdZ
  linear_combination 4 * hZ

private theorem quintic_cofactor {a b Q : ℕ} (hd : 0 < a + b)
    (h : (a + b) * Q = a ^ 5 + b ^ 5) :
    Q + 5 * (a * b) * (a + b) ^ 2 = (a + b) ^ 4 + 5 * (a * b) ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [Nat.mul_add, h]
  ring

private theorem quintic_cofactor_mod {a b Q : ℕ}
    (h : Q + 5 * (a * b) * (a + b) ^ 2 = (a + b) ^ 4 + 5 * (a * b) ^ 2) :
    Q ≡ 5 * (a * b) ^ 2 [MOD (a + b) ^ 2] := by
  let d := a + b
  have hL : 5 * (a * b) * d ^ 2 ≡ 0 [MOD d ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hR : d ^ 4 ≡ 0 [MOD d ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by decide))
  calc
    Q ≡ Q + 5 * (a * b) * d ^ 2 [MOD d ^ 2] := by
      simpa only [add_zero] using (Nat.ModEq.refl Q).add hL.symm
    _ ≡ d ^ 4 + 5 * (a * b) ^ 2 [MOD d ^ 2] := by rw [h]
    _ ≡ 5 * (a * b) ^ 2 [MOD d ^ 2] := by
      simpa only [zero_add] using hR.add (Nat.ModEq.refl (5 * (a * b) ^ 2))


/-- Repeated exponent three with the normalized cubic cofactor. -/
def H1 : Prop :=
  ∀ a b r s t : ℕ, 0 < a → 0 < b → a.Coprime b → r.Prime → 5 ≤ r →
    ¬ 3 ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * 3 + 1 ≤ t →
    t % (2 * 3) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * 3 ∣ q - 1) →
    t < s ^ (3 - 1) → (s ^ (3 - 1)) ^ r ≤ 2 ^ (3 - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨
      (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    4 * (t : ℤ) ^ r = ((s : ℤ) ^ r) ^ 2 + 3 * ((a : ℤ) - b) ^ 2 →
    (a ^ 3 + b ^ 3) / (a + b) ≠ t ^ r

/-- Repeated exponent five with the quintic cofactor modulo the squared linear factor. -/
def H2 : Prop :=
  ∀ a b r s t : ℕ, 0 < a → 0 < b → a.Coprime b → r.Prime → 7 ≤ r →
    ¬ 5 ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * 5 + 1 ≤ t →
    t % (2 * 5) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * 5 ∣ q - 1) →
    t < s ^ (5 - 1) → (s ^ (5 - 1)) ^ r ≤ 2 ^ (5 - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨
      (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    t ^ r + 5 * (a * b) * (s ^ r) ^ 2 = (s ^ r) ^ 4 + 5 * (a * b) ^ 2 →
    t ^ r ≡ 5 * (a * b) ^ 2 [MOD (s ^ r) ^ 2] →
    (a ^ 5 + b ^ 5) / (a + b) ≠ t ^ r

/-- Larger repeated prime and the strict square product bound. -/
def H3 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 11 ≤ k →
    r.Prime → k < r →
    ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨
      (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    (a * b * (s * t)) ^ 2 < (s * t) ^ r →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 a b k r s t ha hb hab hk hOdd hk7 hr hr5 hkr hkD hlin hs ht htmod htOdd
    has hbs hst hts hlt hle hpar hQ
  have hfact : (a + b) * t ^ r = a ^ k + b ^ k := by
    rw [← hQ]
    exact Nat.mul_div_cancel' (sum_dvd_pow_add_pow hOdd)
  by_cases hk3 : k = 3
  · subst k
    have hnorm := cubic_norm (by omega) hfact
    have hlinZ : (a : ℤ) + b = (s : ℤ) ^ r := by exact_mod_cast hlin
    rw [hlinZ] at hnorm
    exact h1 a b r s t ha hb hab hr hr5 hkD hlin hs ht htmod htOdd has hbs hst hts
      hlt hle hpar hnorm hQ
  by_cases hk5 : k = 5
  · subst k
    have hrOdd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    have hr7 : 7 ≤ r := by omega
    have hexp := quintic_cofactor (by omega) hfact
    have hmod := quintic_cofactor_mod hexp
    rw [hlin] at hexp hmod
    exact h2 a b r s t ha hb hab hr hr7 hkD hlin hs ht htmod htOdd has hbs hst hts
      hlt hle hpar hexp hmod hQ
  have hkOdd := Nat.odd_iff.mp hOdd
  have hk2 := hk.two_le
  have hk9 : k ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hk)
  have hk11 : 11 ≤ k := by omega
  have hsum : a ^ k + b ^ k = (s * t) ^ r := by
    rw [← hfact, hlin, mul_pow]
  have hprod := base_product_bound ha hb (Nat.mul_pos (by omega) (by omega))
    (by omega) (by omega) hsum
  exact h3 a b k r s t ha hb hab hk hk11 hr hkr hkD hlin hs ht htmod htOdd has hbs hst hts
    hlt hle hpar hprod hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1

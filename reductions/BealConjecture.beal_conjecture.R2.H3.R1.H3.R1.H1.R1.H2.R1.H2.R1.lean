import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# Radical bound for a power-of-two output

With exponents at least five and seven, the bases contribute at most
`1/5 + 1/7` to the bound on the logarithm of the radical relative to
the output. The fixed base 2 contributes at most `1/12`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

open UniqueFactorizationMonoid

private theorem radical_power_lt {a b p q k u v m n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hup : u ≤ p) (hvq : v ≤ q)
    (hcoeff : (u * v + k * (v + u)) * m ≤ k * n * (u * v))
    (heq : a ^ p + b ^ q = 2 ^ k) :
    radical (2 * a * b) ^ m < (2 ^ k) ^ n := by
  have hau : a ^ u < 2 ^ k := by
    have hle := Nat.pow_le_pow_right ha hup
    have hpos := pow_pos hb q
    omega
  have hbv : b ^ v < 2 ^ k := by
    have hle := Nat.pow_le_pow_right hb hvq
    have hpos := pow_pos ha p
    omega
  let R := radical (2 * a * b)
  have hR : R ≤ 2 * a * b :=
    Nat.le_of_dvd (by positivity) (radical_dvd_self)
  have hprod : R ^ (u * v) < 2 ^ (u * v + k * (v + u)) := by
    calc
      R ^ (u * v) ≤ (2 * a * b) ^ (u * v) := Nat.pow_le_pow_left hR _
      _ = 2 ^ (u * v) * ((a ^ u) ^ v * (b ^ v) ^ u) := by
        rw [mul_pow, mul_pow, pow_mul a u v, ← pow_mul b v u, Nat.mul_comm v u]
        ring
      _ < 2 ^ (u * v) * ((2 ^ k) ^ v * (2 ^ k) ^ u) := by
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hau hv.ne')
            (Nat.pow_lt_pow_left hbv hu.ne')) (by positivity)
      _ = 2 ^ (u * v + k * (v + u)) := by rw [← pow_add, ← pow_mul, ← pow_add]
  have hraised : (R ^ m) ^ (u * v) < ((2 ^ k) ^ n) ^ (u * v) := by
    calc
      (R ^ m) ^ (u * v) = (R ^ (u * v)) ^ m := pow_right_comm _ _ _
      _ < (2 ^ (u * v + k * (v + u))) ^ m := Nat.pow_lt_pow_left hprod hm.ne'
      _ = 2 ^ ((u * v + k * (v + u)) * m) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (k * n * (u * v)) := Nat.pow_le_pow_right (by decide) hcoeff
      _ = ((2 ^ k) ^ n) ^ (u * v) := by simp only [← pow_mul]
  exact (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hu.ne' hv.ne')).mp hraised

/-- The bounded-height or least-exponent case, with the seventh-power bound. -/
def H1 : Prop :=
  ∀ a b p q k : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    p.Prime → q.Prime → 5 ≤ p → p < q → 7 ≤ q → 12 ≤ k →
    ((k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2)) →
    (a ^ p + b ^ q) % 16 = 0 → a ^ p % 16 + b ^ q % 16 = 16 →
    4096 ∣ a ^ p + b ^ q → (k < 24 ∨ (p = 5 ∧ q = 7)) →
    radical (2 * a * b) ^ 7 < (2 ^ k) ^ 3 →
    a ^ p + b ^ q ≠ 2 ^ k

/-- The remaining heights and exponents satisfy the stronger cube bound. -/
def H2 : Prop :=
  ∀ a b p q k : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    p.Prime → q.Prime → 5 ≤ p → p < q → 7 ≤ q → 12 ≤ k →
    ((k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2)) →
    (a ^ p + b ^ q) % 16 = 0 → a ^ p % 16 + b ^ q % 16 = 16 →
    4096 ∣ a ^ p + b ^ q → 24 ≤ k → 11 ≤ q →
    radical (2 * a * b) ^ 3 < 2 ^ k →
    a ^ p + b ^ q ≠ 2 ^ k

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b p q k ha hb hao hbo hab h8 hp hq hp5 hpq hq7 hk h3 h16 hres hd heq
  by_cases h : k < 24 ∨ (p = 5 ∧ q = 7)
  · exact h1 a b p q k ha hb hao hbo hab h8 hp hq hp5 hpq hq7 hk h3 h16 hres hd h
      (radical_power_lt (u := 5) (v := 7) (by omega) (by omega) (by decide) (by decide)
        (by decide) hp5 hq7 (by omega) heq) heq
  have hk24 : 24 ≤ k := by omega
  have hq11 : 11 ≤ q := by
    by_contra! hsmall
    have hqeq : q = 7 := by interval_cases q <;> first | rfl | norm_num at hq
    have hpeq : p = 5 := by
      rw [hqeq] at hpq
      interval_cases p <;> first | rfl | norm_num at hp
    exact h (Or.inr ⟨hpeq, hqeq⟩)
  exact h2 a b p q k ha hb hao hbo hab h8 hp hq hp5 hpq hq7 hk h3 h16 hres hd hk24 hq11
    (by
      simpa using radical_power_lt (u := 5) (v := 11) (m := 3) (n := 1)
        (by omega) (by omega) (by decide) (by decide) (by decide) hp5 hq11 (by omega) heq) heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

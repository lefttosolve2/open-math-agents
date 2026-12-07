import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1

-- Credit: @Cylonyx

/-!
# Radical bounds for a quartic output and fixed even base 2

The lower bound on the odd summand base forces `2^p < c`. Together with
`b^p < c^4`, this controls the extra factor 2 in the radical estimate.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H2_R1

open UniqueFactorizationMonoid

private theorem quartic_radical_bound {b c p k : ℕ} (hb : 17 ≤ b) (hp : 0 < p)
    (heq : 2 ^ k + b ^ p = c ^ 4) :
    2 ^ p < c ∧ radical (2 * b * c) ^ p < c ^ (p + 5) := by
  have hbp : b ^ p < c ^ 4 := by
    have := pow_pos (by decide : 0 < (2 : ℕ)) k
    omega
  have hc : 2 ^ p < c := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      ((2 : ℕ) ^ p) ^ 4 = ((2 : ℕ) ^ 4) ^ p := pow_right_comm _ _ _
      _ ≤ b ^ p := Nat.pow_le_pow_left (by omega : (2 : ℕ) ^ 4 ≤ b) p
      _ < c ^ 4 := hbp
  have hcpos : 0 < c := (pow_pos (by decide : 0 < (2 : ℕ)) p).trans hc
  refine ⟨hc, ?_⟩
  calc
    radical (2 * b * c) ^ p ≤ (2 * b * c) ^ p :=
      Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) (radical_dvd_self)) p
    _ = 2 ^ p * b ^ p * c ^ p := by rw [mul_pow, mul_pow]
    _ < c * c ^ 4 * c ^ p :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hc hbp) (pow_pos hcpos p)
    _ = c ^ (p + 5) := by rw [← pow_succ', ← pow_add, Nat.add_comm]

private theorem compare_radical_power {R c p m : ℕ} (hp : 0 < p) (hc : 0 < c)
    (hm : 0 < m) (hcoeff : (p + 5) * m ≤ 4 * p) (hR : R ^ p < c ^ (p + 5)) :
    R ^ m < c ^ 4 := by
  apply (Nat.pow_lt_pow_iff_left hp.ne').mp
  calc
    (R ^ m) ^ p = (R ^ p) ^ m := pow_right_comm _ _ _
    _ < (c ^ (p + 5)) ^ m := Nat.pow_lt_pow_left hR hm.ne'
    _ = c ^ ((p + 5) * m) := (pow_mul _ _ _).symm
    _ ≤ c ^ (4 * p) := Nat.pow_le_pow_right hc hcoeff
    _ = (c ^ 4) ^ p := pow_mul _ _ _

/-- Prime exponents from five through thirteen with the square-radical bound. -/
def H1 : Prop :=
  ∀ b c p k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c →
    p.Prime → 5 ≤ p → p ≤ 13 → ¬ IsSquare b → Odd k → 3 ≤ k →
    b % 8 = 1 → 17 ≤ b → 3 ≤ c → ¬ 3 ∣ b →
    ((b % 3 = 1 ∧ 3 ∣ c) ∨ (b % 3 = 2 ∧ ¬ 3 ∣ c)) →
    ((k = 3 ∧ b % 16 = 9 ∧ b ^ p % 16 = 9) ∨ (5 ≤ k ∧ b % 16 = 1 ∧ b ^ p % 16 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ 4 ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ 4 ≠ d ^ 3) →
    2 ^ p < c → radical (2 * b * c) ^ 2 < c ^ 4 →
    2 ^ k + b ^ p ≠ c ^ 4

/-- Larger prime exponents with the stronger cube-radical bound. -/
def H2 : Prop :=
  ∀ b c p k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c →
    p.Prime → 17 ≤ p → ¬ IsSquare b → Odd k → 3 ≤ k →
    b % 8 = 1 → 17 ≤ b → 3 ≤ c → ¬ 3 ∣ b →
    ((b % 3 = 1 ∧ 3 ∣ c) ∨ (b % 3 = 2 ∧ ¬ 3 ∣ c)) →
    ((k = 3 ∧ b % 16 = 9 ∧ b ^ p % 16 = 9) ∨ (5 ≤ k ∧ b % 16 = 1 ∧ b ^ p % 16 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ 4 ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ 4 ≠ d ^ 3) →
    2 ^ p < c → radical (2 * b * c) ^ 3 < c ^ 4 →
    2 ^ k + b ^ p ≠ c ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 b c p k hbo hco hbc hp hp5 hsq hko hk h8 hb hc h3b h3 h16 hcube hsquare heq
  obtain ⟨hgt, hR⟩ := quartic_radical_bound hb hp.pos heq
  by_cases hp13 : p ≤ 13
  · exact h1 b c p k hbo hco hbc hp hp5 hp13 hsq hko hk h8 hb hc h3b h3 h16 hcube hsquare
      hgt (compare_radical_power hp.pos (by omega) (by decide) (by omega) hR) heq
  have hp17 : 17 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hp
  exact h2 b c p k hbo hco hbc hp hp17 hsq hko hk h8 hb hc h3b h3 h16 hcube hsquare
    hgt (compare_radical_power hp.pos (by omega) (by decide) (by omega) hR) heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H2_R1

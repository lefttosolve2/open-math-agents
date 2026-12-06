import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1

/-!
# Beal's Conjecture (Odd-`B` Branch of `A^4 + B^p = C^4`): `4*p`-Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H1` (`(u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p`
for primes `p ≥ 5`, odd coprime `0 < u < v`, and `w` with all prime divisors `≡ 1 (mod 4)`).

Factoring `(u ^ 2) ^ p + (v ^ 2) ^ p = (u ^ 2 + v ^ 2) * Q` separates the unramified branch (`H2`)
from the ramified branch (`H3`, which is possible ONLY when `p % 4 = 1`) and proves unconditionally
in `H1`:
* Full pairwise coprimality `u.Coprime w ∧ v.Coprime w`, `w % 4 = 1`, and `2 ≤ w`.
* Every prime divisor `q ∣ b` of the cofactor satisfies `4 * p ∣ q - 1` (combining `q % 4 = 1`
  with the cyclotomic order `2 * p ∣ q - 1`).
* Complete unramified (`u ^ 2 + v ^ 2 = 2 * a ^ p`, `Q = b ^ p`) vs ramified (`p % 4 = 1`,
  `(u ^ 2 + v ^ 2) * p = 2 * a ^ p`, `Q = p * b ^ p`) descent with `v_p(Q) = 1`, `1 < b`, and
  `a % 4 = 1 ∧ b % 4 = 1`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1

/-- Every hypothetical solution to `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` (`p ≥ 5` prime)
satisfies pairwise coprimality, `w % 4 = 1`, `2 ≤ w`, and the full unramified/ramified
cyclotomic descent with `4 * p ∣ q - 1` on every prime divisor `q ∣ b` (and `p % 4 = 1` in the
ramified branch). -/
def H1 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < u → u < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p →
    (u.Coprime w ∧ v.Coprime w ∧ w % 4 = 1 ∧ 2 ≤ w) ∧
    ((¬ p ∣ u ^ 2 + v ^ 2 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        ¬ p ∣ a ∧ ¬ p ∣ b ∧ a % 4 = 1 ∧ b % 4 = 1 ∧
        (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) ∧
        u ^ 2 + v ^ 2 = 2 * a ^ p ∧ ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = b ^ p) ∨
     (p ∣ u ^ 2 + v ^ 2 ∧ p % 4 = 1 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        p ∣ a ∧ ¬ p ∣ b ∧ a % 4 = 1 ∧ b % 4 = 1 ∧
        (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) ∧
        (u ^ 2 + v ^ 2) * p = 2 * a ^ p ∧ ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = p * b ^ p))

/-- Unramified branch (`¬ p ∣ u ^ 2 + v ^ 2`): covers all `p ≡ 3 (mod 4)` and unramified
`p ≡ 1 (mod 4)` solutions, with `u ^ 2 + v ^ 2 = 2 * a ^ p`, cofactor `= b ^ p`, `1 < b`, and
`4 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H2 : Prop :=
  ∀ p u v w a b : ℕ, p.Prime → 5 ≤ p → 0 < u → u < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
    u.Coprime w → v.Coprime w → w % 4 = 1 → 2 ≤ w →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    ¬ p ∣ u ^ 2 + v ^ 2 → 0 < a → 1 < b → a.Coprime b →
    ¬ p ∣ a → ¬ p ∣ b → a % 4 = 1 → b % 4 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    u ^ 2 + v ^ 2 = 2 * a ^ p → ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = b ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

/-- Ramified branch (`p % 4 = 1` and `p ∣ u ^ 2 + v ^ 2`): `(u ^ 2 + v ^ 2) * p = 2 * a ^ p`,
cofactor `= p * b ^ p`, `1 < b`, and `4 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H3 : Prop :=
  ∀ p u v w a b : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 → 0 < u → u < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
    u.Coprime w → v.Coprime w → w % 4 = 1 → 2 ≤ w →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    p ∣ u ^ 2 + v ^ 2 → 0 < a → 1 < b → a.Coprime b →
    p ∣ a → ¬ p ∣ b → a % 4 = 1 → b % 4 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    (u ^ 2 + v ^ 2) * p = 2 * a ^ p → ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = p * b ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 p u v w hp hp5 hu huv hw huo hvo hwo hcop hqw heq
  obtain ⟨⟨hcuw, hcvw, hw4, hw2⟩, hdesc⟩ :=
    h1 p u v w hp hp5 hu huv hw huo hvo hwo hcop hqw heq
  rcases hdesc with ⟨hnp, a, b, ha, hb, hab, hpa, hpb, ha4, hb4, hq4p, hsum, hcof⟩ |
      ⟨hpd, hp4, a, b, ha, hb, hab, hpa, hpb, ha4, hb4, hq4p, hsum, hcof⟩
  · exact h2 p u v w a b hp hp5 hu huv hw huo hvo hwo hcop hcuw hcvw hw4 hw2 hqw
      hnp ha hb hab hpa hpb ha4 hb4 hq4p hsum hcof heq
  · exact h3 p u v w a b hp hp5 hp4 hu huv hw huo hvo hwo hcop hcuw hcvw hw4 hw2 hqw
      hpd ha hb hab hpa hpb ha4 hb4 hq4p hsum hcof heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1

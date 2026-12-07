import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1

/-!
# Beal's Conjecture (`(u^2)^p + (v^2)^p ≠ 2 * w^p` under `R1.H2.R2.H3.R1`): `4*p`-Cyclotomic Cofactor Descent

Reduction of `BealConjecture.beal_conjecture.R1.H2.R2.H3.R1.H2` (`(u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p`
for primes `p ≥ 5`, odd coprime `0 < v < u`, `w % 4 = 1`, pairwise coprime with `w`).

Upgrades the sum-of-two-squares descent on `u ^ 2 + v ^ 2` by proving unconditionally (`H1`) the
companion **cofactor descent** `Q = ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2)` with `v_p(Q) = 1`,
`1 < b`, `a.Coprime b`, `a % 4 = 1 ∧ b % 4 = 1`, and **`4 * p ∣ q - 1`** for every prime divisor
`q ∣ b`, and separates the unramified branch (`H2`, covering all `p ≡ 3 (mod 4)` and unramified
`p ≡ 1 (mod 4)`) from the ramified branch (`H3`, `p % 4 = 1`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1

/-- Every hypothetical solution to `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` (`p ≥ 5` prime)
admits full unramified/ramified cofactor descent with `1 < b`, `a.Coprime b`, `a % 4 = 1`,
`b % 4 = 1`, and `4 * p ∣ q - 1` for every prime `q ∣ b`. -/
def H1 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → 0 < w → u.Coprime v →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime w → v.Coprime w →
    (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p →
    (¬ p ∣ u ^ 2 + v ^ 2 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
      ¬ p ∣ a ∧ ¬ p ∣ b ∧ a % 4 = 1 ∧ b % 4 = 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) ∧
      u ^ 2 + v ^ 2 = 2 * a ^ p ∧ ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = b ^ p) ∨
    (p ∣ u ^ 2 + v ^ 2 ∧ p % 4 = 1 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
      p ∣ a ∧ ¬ p ∣ b ∧ a % 4 = 1 ∧ b % 4 = 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) ∧
      (u ^ 2 + v ^ 2) * p = 2 * a ^ p ∧ ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = p * b ^ p)

/-- Unramified branch (`¬ p ∣ u ^ 2 + v ^ 2`) with `u ^ 2 + v ^ 2 = 2 * a ^ p`, cofactor `= b ^ p`,
`1 < b`, and `4 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H2 : Prop :=
  ∀ p u v w a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → 0 < w → u.Coprime v →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime w → v.Coprime w →
    ¬ p ∣ u ^ 2 + v ^ 2 → 0 < a → 1 < b → a.Coprime b →
    ¬ p ∣ a → ¬ p ∣ b → a % 4 = 1 → b % 4 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    u ^ 2 + v ^ 2 = 2 * a ^ p → ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = b ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

/-- Ramified branch (`p % 4 = 1` and `p ∣ u ^ 2 + v ^ 2`) with `(u ^ 2 + v ^ 2) * p = 2 * a ^ p`,
cofactor `= p * b ^ p`, `1 < b`, and `4 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H3 : Prop :=
  ∀ p u v w a b : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 → 0 < v → v < u → 0 < w → u.Coprime v →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime w → v.Coprime w →
    p ∣ u ^ 2 + v ^ 2 → 0 < a → 1 < b → a.Coprime b →
    p ∣ a → ¬ p ∣ b → a % 4 = 1 → b % 4 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    (u ^ 2 + v ^ 2) * p = 2 * a ^ p → ((u ^ 2) ^ p + (v ^ 2) ^ p) / (u ^ 2 + v ^ 2) = p * b ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 p u v w hp hp5 hv hvu hw huv huo hvo hw4 huw hvw _ha heq
  rcases h1 p u v w hp hp5 hv hvu hw huv huo hvo hw4 huw hvw heq with
      ⟨hnp, a, b, ha, hb, hab, hpa, hpb, ha4, hb4, hq4p, hsum, hcof⟩ |
      ⟨hpd, hp4, a, b, ha, hb, hab, hpa, hpb, ha4, hb4, hq4p, hsum, hcof⟩
  · exact h2 p u v w a b hp hp5 hv hvu hw huv huo hvo hw4 huw hvw
      hnp ha hb hab hpa hpb ha4 hb4 hq4p hsum hcof heq
  · exact h3 p u v w a b hp hp5 hp4 hv hvu hw huv huo hvo hw4 huw hvw
      hpd ha hb hab hpa hpb ha4 hb4 hq4p hsum hcof heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1

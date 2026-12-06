import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1

/-!
# Beal's Conjecture (Even-`B` Branch of `A^4 + B^p = C^4`): `2*p`-th Power Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H2`
(`(u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p` for primes `p ≥ 5`, `k ≥ 1`, odd
coprime `u, v, w`, `w % 8 = 1`, and all prime divisors `q ∣ w` satisfying `q % 4 = 1`).

Factoring `w ^ p - (u ^ 2) ^ p = (w - u ^ 2) * Q` separates the unramified branch (`H2`, `¬ p ∣ w - u ^ 2`)
from the ramified branch (`H3`, `p ∣ w - u ^ 2`) and proves unconditionally in `H1`:
* Full pairwise coprimality `u.Coprime w ∧ v.Coprime w`, `u ^ 2 < w`, and `w % 16 = u ^ 2 % 16`.
* Complete `2 * p`-th power cyclotomic descent with `v_p(Q) = 1`, `1 < b`, odd coprime `a, b`,
  and `2 * p ∣ q - 1` for every prime divisor `q ∣ b`:
  - Unramified: `w = u ^ 2 + 2 ^ (2 * p * k - 6) * a ^ (2 * p)` and
    `(w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = b ^ (2 * p)`.
  - Ramified: `(w - u ^ 2) * p = 2 ^ (2 * p * k - 6) * a ^ (2 * p)` and
    `(w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = p * b ^ (2 * p)`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- Every hypothetical solution to `(u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p = w ^ p`
satisfies pairwise coprimality, `u ^ 2 < w`, `w % 16 = u ^ 2 % 16`, and the full unramified/ramified
`2 * p`-th power cyclotomic descent with `2 * p ∣ q - 1` on every prime divisor `q ∣ b`. -/
def H1 : Prop :=
  ∀ p u v w k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → 0 < u → 0 < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
    w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p = w ^ p →
    (u.Coprime w ∧ v.Coprime w ∧ u ^ 2 < w ∧ w % 16 = u ^ 2 % 16) ∧
    ((¬ p ∣ w - u ^ 2 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        w = u ^ 2 + 2 ^ (2 * p * k - 6) * a ^ (2 * p) ∧
        (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = b ^ (2 * p)) ∨
     (p ∣ w - u ^ 2 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ p ∣ a ∧ ¬ p ∣ b ∧
        (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        (w - u ^ 2) * p = 2 ^ (2 * p * k - 6) * a ^ (2 * p) ∧
        (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = p * b ^ (2 * p)))

/-- Unramified even-`B` branch (`¬ p ∣ w - u ^ 2`) with `w = u ^ 2 + 2 ^ (2 * p * k - 6) * a ^ (2 * p)`,
cofactor `= b ^ (2 * p)`, `1 < b`, and `2 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H2 : Prop :=
  ∀ p u v w k a b : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → 0 < u → 0 < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
    u.Coprime w → v.Coprime w → u ^ 2 < w → w % 8 = 1 → w % 16 = u ^ 2 % 16 →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    ¬ p ∣ w - u ^ 2 → 0 < a → 1 < b → a.Coprime b →
    a % 2 = 1 → b % 2 = 1 → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    w = u ^ 2 + 2 ^ (2 * p * k - 6) * a ^ (2 * p) →
    (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = b ^ (2 * p) →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p

/-- Ramified even-`B` branch (`p ∣ w - u ^ 2`) with `(w - u ^ 2) * p = 2 ^ (2 * p * k - 6) * a ^ (2 * p)`,
cofactor `= p * b ^ (2 * p)`, `1 < b`, and `2 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H3 : Prop :=
  ∀ p u v w k a b : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → 0 < u → 0 < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
    u.Coprime w → v.Coprime w → u ^ 2 < w → w % 8 = 1 → w % 16 = u ^ 2 % 16 →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    p ∣ w - u ^ 2 → 0 < a → 1 < b → a.Coprime b →
    a % 2 = 1 → b % 2 = 1 → p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    (w - u ^ 2) * p = 2 ^ (2 * p * k - 6) * a ^ (2 * p) →
    (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = p * b ^ (2 * p) →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 p u v w k hp hp5 hk hu hv hw huo hvo hwo hcop hw8 hqw heq
  obtain ⟨⟨hcuw, hcvw, hlt, hw16⟩, hdesc⟩ :=
    h1 p u v w k hp hp5 hk hu hv hw huo hvo hwo hcop hw8 hqw heq
  rcases hdesc with ⟨hnp, a, b, ha, hb, hab, hao, hbo, hpa, hpb, hq2p, hsum, hcof⟩ |
      ⟨hpd, a, b, ha, hb, hab, hao, hbo, hpa, hpb, hq2p, hsum, hcof⟩
  · exact h2 p u v w k a b hp hp5 hk hu hv hw huo hvo hwo hcop hcuw hcvw hlt hw8 hw16 hqw
      hnp ha hb hab hao hbo hpa hpb hq2p hsum hcof heq
  · exact h3 p u v w k a b hp hp5 hk hu hv hw huo hvo hwo hcop hcuw hcvw hlt hw8 hw16 hqw
      hpd ha hb hab hao hbo hpa hpb hq2p hsum hcof heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1

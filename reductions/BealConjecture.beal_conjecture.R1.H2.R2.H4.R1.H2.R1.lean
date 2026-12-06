import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1

/-!
# Beal's Conjecture (`(u^2)^p + (2^(p-3))^2*(v^2)^p ≠ w^p` under `R1.H2.R2.H4.R1`): `2*p`-th Power Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R1.H2.R2.H4.R1.H2`.

Factors `w ^ p - (u ^ 2) ^ p = (w - u ^ 2) * Q = 2 ^ (2 * p - 6) * v ^ (2 * p)` to establish
unconditionally (`H1`) the mod-16 relation `w % 16 = u ^ 2 % 16` and the complete unramified/ramified
`2 * p`-th power cyclotomic descent with `v_p(Q) = 1`, `1 < b`, and `2 * p ∣ q - 1` for every prime
divisor `q ∣ b`, separating the unramified branch (`H2`) from the ramified branch (`H3`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1

/-- Unconditional `w % 16 = u ^ 2 % 16` and full unramified/ramified `2 * p`-th power cyclotomic
descent for `(u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p` (`p ≥ 5` prime). -/
def H1 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → 0 < w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    Odd u → w % 8 = 1 → u ^ 2 < w →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p →
    w % 16 = u ^ 2 % 16 ∧
    ((¬ p ∣ w - u ^ 2 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        b % 2 = 1 ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        w = u ^ 2 + (2 ^ (p - 3)) ^ 2 * a ^ (2 * p) ∧
        (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = b ^ (2 * p)) ∨
     (p ∣ w - u ^ 2 ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        b % 2 = 1 ∧ p ∣ a ∧ ¬ p ∣ b ∧
        (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        (w - u ^ 2) * p = (2 ^ (p - 3)) ^ 2 * a ^ (2 * p) ∧
        (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = p * b ^ (2 * p)))

/-- Unramified branch (`¬ p ∣ w - u ^ 2`) with `w = u ^ 2 + (2 ^ (p - 3)) ^ 2 * a ^ (2 * p)`,
cofactor `= b ^ (2 * p)`, `1 < b`, and `2 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H2 : Prop :=
  ∀ p u v w a b : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → 0 < w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    Odd u → w % 8 = 1 → w % 16 = u ^ 2 % 16 → u ^ 2 < w →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p → (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    ¬ p ∣ w - u ^ 2 → 0 < a → 1 < b → a.Coprime b →
    b % 2 = 1 → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    w = u ^ 2 + (2 ^ (p - 3)) ^ 2 * a ^ (2 * p) →
    (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = b ^ (2 * p) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

/-- Ramified branch (`p ∣ w - u ^ 2`) with `(w - u ^ 2) * p = (2 ^ (p - 3)) ^ 2 * a ^ (2 * p)`,
cofactor `= p * b ^ (2 * p)`, `1 < b`, and `2 * p ∣ q - 1` for all primes `q ∣ b`. -/
def H3 : Prop :=
  ∀ p u v w a b : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → 0 < w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    Odd u → w % 8 = 1 → w % 16 = u ^ 2 % 16 → u ^ 2 < w →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p → (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    p ∣ w - u ^ 2 → 0 < a → 1 < b → a.Coprime b →
    b % 2 = 1 → p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    (w - u ^ 2) * p = (2 ^ (p - 3)) ^ 2 * a ^ (2 * p) →
    (w ^ p - (u ^ 2) ^ p) / (w - u ^ 2) = p * b ^ (2 * p) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3 p u v w hp hp5 hu hv hw hcop hcuw hcvw huOdd hw8 hlt hmodp hmod3 heq
  obtain ⟨hw16, hdesc⟩ := h1 p u v w hp hp5 hu hv hw hcop hcuw hcvw huOdd hw8 hlt heq
  rcases hdesc with ⟨hnp, a, b, ha, hb, hab, hbo, hpa, hpb, hq2p, hsum, hcof⟩ |
      ⟨hpd, a, b, ha, hb, hab, hbo, hpa, hpb, hq2p, hsum, hcof⟩
  · exact h2 p u v w a b hp hp5 hu hv hw hcop hcuw hcvw huOdd hw8 hw16 hlt hmodp hmod3
      hnp ha hb hab hbo hpa hpb hq2p hsum hcof heq
  · exact h3 p u v w a b hp hp5 hu hv hw hcop hcuw hcvw huOdd hw8 hw16 hlt hmodp hmod3
      hpd ha hb hab hbo hpa hpb hq2p hsum hcof heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1

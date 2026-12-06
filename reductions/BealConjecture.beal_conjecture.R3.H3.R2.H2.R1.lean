import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2

/-!
# Beal's Conjecture (Darmon-Merel Signatures `(p, p, 3)` and `(p, p, 4)` under `R3.H3.R2`): Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R3.H3.R2.H2` (`u ^ p + v ^ p ≠ w ^ 3 ∧ u ^ p + v ^ p ≠ w ^ 4`
for primes `p ≥ 5` and coprime positive `u, v`).

This reduction separates signatures `(p, p, 3)` (`H2`) and `(p, p, 4)` (`H3`) and establishes
unconditional local obstructions and the full unramified/ramified `p`-th cyclotomic cofactor
descent for every hypothetical solution (`H1`):
* Full pairwise coprimality `u.Coprime w ∧ v.Coprime w`, `u ≠ v`, and `2 ≤ w`.
* 2-adic / mod-16 obstructions:
  - For `r = 3`: `Even w → 8 ∣ u + v`.
  - For `r = 4`: `Even w → 16 ∣ u + v`, `Even u → v % 16 = 1`, and `Even v → u % 16 = 1`.
* Complete `p`-th cyclotomic descent with `v_p(Q) = 1` in the ramified case and `2 * p ∣ q - 1`
  for every prime divisor `q ∣ b` (`1 < b`, `b` odd):
  - Unramified (`¬ p ∣ u + v`): `u + v = a ^ r` and `(u ^ p + v ^ p) / (u + v) = b ^ r`.
  - Ramified (`p ∣ u + v`): `(u + v) * p = a ^ r` and `(u ^ p + v ^ p) / (u + v) = p * b ^ r`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1

/-- Every hypothetical coprime solution to `u ^ p + v ^ p = w ^ r` (`p ≥ 5` prime, `r ∈ {3, 4}`)
satisfies pairwise coprimality, `u ≠ v`, `2 ≤ w`, 2-adic/mod-16 obstructions, and the full
unramified/ramified `p`-th cyclotomic cofactor descent with `2 * p ∣ q - 1` on prime divisors `q ∣ b`. -/
def H1 : Prop :=
  ∀ p r u v w : ℕ, p.Prime → 5 ≤ p → (r = 3 ∨ r = 4) → 0 < u → 0 < v → u.Coprime v →
    u ^ p + v ^ p = w ^ r →
    (u.Coprime w ∧ v.Coprime w ∧ u ≠ v ∧ 2 ≤ w) ∧
    (r = 3 → Even w → 8 ∣ u + v) ∧
    (r = 4 → (Even w → 16 ∣ u + v) ∧ (Even u → v % 16 = 1) ∧ (Even v → u % 16 = 1)) ∧
    ((¬ p ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        u + v = a ^ r ∧ (u ^ p + v ^ p) / (u + v) = b ^ r) ∨
     (p ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        (u + v) * p = a ^ r ∧ (u ^ p + v ^ p) / (u + v) = p * b ^ r))

/-- Signature `(p, p, 3)` (`u ^ p + v ^ p ≠ w ^ 3`, `p ≥ 5` prime) equipped with 2-adic
obstructions and full `p`-th cyclotomic cofactor descent. -/
def H2 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → u.Coprime v →
    (u.Coprime w ∧ v.Coprime w ∧ u ≠ v ∧ 2 ≤ w) →
    (Even w → 8 ∣ u + v) →
    ((¬ p ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        u + v = a ^ 3 ∧ (u ^ p + v ^ p) / (u + v) = b ^ 3) ∨
     (p ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        (u + v) * p = a ^ 3 ∧ (u ^ p + v ^ p) / (u + v) = p * b ^ 3)) →
    u ^ p + v ^ p ≠ w ^ 3

/-- Signature `(p, p, 4)` (`u ^ p + v ^ p ≠ w ^ 4`, `p ≥ 5` prime) equipped with mod-16/2-adic
obstructions and full `p`-th cyclotomic cofactor descent. -/
def H3 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → u.Coprime v →
    (u.Coprime w ∧ v.Coprime w ∧ u ≠ v ∧ 2 ≤ w) →
    ((Even w → 16 ∣ u + v) ∧ (Even u → v % 16 = 1) ∧ (Even v → u % 16 = 1)) →
    ((¬ p ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        u + v = a ^ 4 ∧ (u ^ p + v ^ p) / (u + v) = b ^ 4) ∨
     (p ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
        (u + v) * p = a ^ 4 ∧ (u ^ p + v ^ p) / (u + v) = p * b ^ 4)) →
    u ^ p + v ^ p ≠ w ^ 4

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2.H2 := by
  intro h1 h2 h3 p u v w hp hp5 hu hv huv
  refine ⟨?_, ?_⟩
  · intro heq
    obtain ⟨hbasic, hmod3, _, hdesc⟩ := h1 p 3 u v w hp hp5 (Or.inl rfl) hu hv huv heq
    exact h2 p u v w hp hp5 hu hv huv hbasic (hmod3 rfl) hdesc heq
  · intro heq
    obtain ⟨hbasic, _, hmod4, hdesc⟩ := h1 p 4 u v w hp hp5 (Or.inr rfl) hu hv huv heq
    exact h3 p u v w hp hp5 hu hv huv hbasic (hmod4 rfl) hdesc heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1

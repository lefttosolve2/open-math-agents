import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1

/-!
# Beal's Conjecture (Signature `(3, 3, r)` under `R3.H4.R1`): Local Obstructions and Cubic Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R3.H4.R1.H3` (`u ^ 3 + v ^ 3 ≠ w ^ r` for `r = 4`
or prime `r ≥ 5`, positive coprime `u, v`).

This reduction separates `r = 4` (Bruin 1999) from prime exponents `r ≥ 5` (open in general) and
establishes unconditional structural invariants and the complete unramified/ramified cubic
cyclotomic factorization for every hypothetical solution:
* Full pairwise coprimality `u.Coprime w ∧ v.Coprime w`, distinctness `u ≠ v`, and `2 ≤ w`.
* For `r = 4`: mod-7 and mod-9 obstructions (`w % 7 ≠ 3 ∧ w % 7 ≠ 4 ∧ w % 9 ≠ 4 ∧ w % 9 ≠ 5`),
  plus 2-adic obstructions (`Even w → 16 ∣ u + v`, `Even u → v % 8 = 1`, `Even v → u % 8 = 1`).
* Cubic cyclotomic cofactor descent: either unramified (`¬ 3 ∣ u + v`, `u + v = a ^ r`,
  `u ^ 2 + v ^ 2 = u * v + b ^ r`, `4 * b ^ r = a ^ (2 * r) + 3 * t ^ 2`) or ramified
  (`3 ∣ u + v`, `3 * (u + v) = a ^ r`, `u ^ 2 + v ^ 2 = u * v + 3 * b ^ r`,
  `12 * b ^ r = (u + v) ^ 2 + 3 * t ^ 2`), with `b` odd and every prime `q ∣ b` satisfying `6 ∣ q - 1`.

* `H1`: Unconditional proof of all local obstructions and the full cubic cyclotomic descent.
* `H2`: Signature `(3, 3, 4)` (`u ^ 3 + v ^ 3 ≠ w ^ 4`) equipped with all local obstructions and
  cubic cyclotomic descent.
* `H3`: Signature `(3, 3, r)` for primes `r ≥ 5` equipped with full cubic cyclotomic descent.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1

/-- Every hypothetical coprime solution to `u ^ 3 + v ^ 3 = w ^ r` (`r = 4` or prime `r ≥ 5`)
satisfies full pairwise coprimality, `u ≠ v`, `2 ≤ w`, mod-7/9/8/16 obstructions for `r = 4`,
and the unramified or ramified cubic cyclotomic cofactor descent with `6 ∣ q - 1` on all prime
divisors `q ∣ b`. -/
def H1 : Prop :=
  ∀ r u v w : ℕ, (r = 4 ∨ (r.Prime ∧ 5 ≤ r)) → 0 < u → 0 < v → u.Coprime v →
    u ^ 3 + v ^ 3 = w ^ r →
    (u.Coprime w ∧ v.Coprime w ∧ u ≠ v ∧ 2 ≤ w) ∧
    (r = 4 → w % 7 ≠ 3 ∧ w % 7 ≠ 4 ∧ w % 9 ≠ 4 ∧ w % 9 ≠ 5 ∧
      (Even w → 16 ∣ u + v) ∧ (Even u → v % 8 = 1) ∧ (Even v → u % 8 = 1)) ∧
    ((¬ 3 ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1) ∧
        u + v = a ^ r ∧ u ^ 2 + v ^ 2 = u * v + b ^ r ∧
        4 * b ^ r = a ^ (2 * r) + 3 * (Int.natAbs ((u : ℤ) - v)) ^ 2) ∨
     (3 ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1) ∧
        3 * (u + v) = a ^ r ∧ u ^ 2 + v ^ 2 = u * v + 3 * b ^ r ∧
        12 * b ^ r = (u + v) ^ 2 + 3 * (Int.natAbs ((u : ℤ) - v)) ^ 2))

/-- Signature `(3, 3, 4)` (`u ^ 3 + v ^ 3 ≠ w ^ 4`) equipped with all local obstructions and
the full cubic cyclotomic descent. -/
def H2 : Prop :=
  ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v →
    (u.Coprime w ∧ v.Coprime w ∧ u ≠ v ∧ 2 ≤ w) →
    (w % 7 ≠ 3 ∧ w % 7 ≠ 4 ∧ w % 9 ≠ 4 ∧ w % 9 ≠ 5 ∧
      (Even w → 16 ∣ u + v) ∧ (Even u → v % 8 = 1) ∧ (Even v → u % 8 = 1)) →
    ((¬ 3 ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1) ∧
        u + v = a ^ 4 ∧ u ^ 2 + v ^ 2 = u * v + b ^ 4 ∧
        4 * b ^ 4 = a ^ 8 + 3 * (Int.natAbs ((u : ℤ) - v)) ^ 2) ∨
     (3 ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1) ∧
        3 * (u + v) = a ^ 4 ∧ u ^ 2 + v ^ 2 = u * v + 3 * b ^ 4 ∧
        12 * b ^ 4 = (u + v) ^ 2 + 3 * (Int.natAbs ((u : ℤ) - v)) ^ 2)) →
    u ^ 3 + v ^ 3 ≠ w ^ 4

/-- Signature `(3, 3, r)` for primes `r ≥ 5` equipped with full cubic cyclotomic descent. -/
def H3 : Prop :=
  ∀ r u v w : ℕ, r.Prime → 5 ≤ r → 0 < u → 0 < v → u.Coprime v →
    (u.Coprime w ∧ v.Coprime w ∧ u ≠ v ∧ 2 ≤ w) →
    ((¬ 3 ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1) ∧
        u + v = a ^ r ∧ u ^ 2 + v ^ 2 = u * v + b ^ r ∧
        4 * b ^ r = a ^ (2 * r) + 3 * (Int.natAbs ((u : ℤ) - v)) ^ 2) ∨
     (3 ∣ u + v ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ q : ℕ, q.Prime → q ∣ b → 6 ∣ q - 1) ∧
        3 * (u + v) = a ^ r ∧ u ^ 2 + v ^ 2 = u * v + 3 * b ^ r ∧
        12 * b ^ r = (u + v) ^ 2 + 3 * (Int.natAbs ((u : ℤ) - v)) ^ 2)) →
    u ^ 3 + v ^ 3 ≠ w ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1.H3 := by
  intro h1 h2 h3 r u v w hr hu hv huv heq
  obtain ⟨hbasic, hmod4, hdesc⟩ := h1 r u v w hr hu hv huv heq
  rcases hr with rfl | ⟨hrp, hr5⟩
  · exact h2 u v w hu hv huv hbasic (hmod4 rfl) hdesc heq
  · exact h3 r u v w hrp hr5 hu hv huv hbasic hdesc heq

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1

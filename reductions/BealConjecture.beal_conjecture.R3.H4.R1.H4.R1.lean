import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1
import Mathlib

/-!
# Ramified distinct-prime cyclotomic step: Wieferich-strength congruence and exponent ordering

Reduction BealConjecture.beal_conjecture.R3.H4.R1.H4.R1 of step
BealConjecture.beal_conjecture.R3.H4.R1.H4.

For distinct primes p, r >= 5 with p | u + v, (u + v) * p = s ^ r, and
(u ^ p + v ^ p) / (u + v) = p * t ^ r where p does not divide t and every prime
dividing t satisfies 2 * p | q - 1:
- H1 proves all elementary arithmetic and Wieferich-strength obstructions:
  p | s, p ^ (r - 1) | u + v, 2 * p + 1 <= t, t % (2 * p) = 1, t ^ r % (2 * p) = 1,
  Odd t, s.Coprime t, the cancelled super-Taylor congruence
  ((u + v : Nat) : Int) | t ^ r - u ^ (p - 1), the Wieferich-power congruence
  (p : Int) ^ (r - 1) | t ^ r - u ^ (p - 1), and the 2-adic / mod-8 obstruction
  (2 | s -> 2 ^ r | u + v and t ^ r % 8 = 1).
- H2 isolates the subcase p < r carrying all proven obstructions.
- H3 isolates the subcase r < p carrying all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1

/-- Arithmetic, coprimality, 2-adic, mod-8, and Wieferich-power Taylor obstructions for any
ramified distinct-prime cyclotomic solution with primes p, r >= 5. -/
def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → r ≠ p → p ∣ u + v → (u + v) * p = s ^ r →
    ¬ p ∣ t → 1 < t → (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    (u ^ p + v ^ p) / (u + v) = p * t ^ r →
    p ∣ s ∧ p ^ (r - 1) ∣ u + v ∧ 2 * p + 1 ≤ t ∧ t % (2 * p) = 1 ∧
      t ^ r % (2 * p) = 1 ∧ Odd t ∧ s.Coprime t ∧
      ((u + v : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) ∧
      (p : ℤ) ^ (r - 1) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) ∧
      (2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = 1)

/-- Ramified distinct-prime cyclotomic step with p < r and all proven obstructions. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → p < r → p ∣ u + v → (u + v) * p = s ^ r →
    p ∣ s → p ^ (r - 1) ∣ u + v → ¬ p ∣ t → 2 * p + 1 ≤ t →
    t % (2 * p) = 1 → t ^ r % (2 * p) = 1 → Odd t → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((u + v : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) →
    (p : ℤ) ^ (r - 1) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) →
    (2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = 1) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

/-- Ramified distinct-prime cyclotomic step with r < p and all proven obstructions. -/
def H3 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → r < p → p ∣ u + v → (u + v) * p = s ^ r →
    p ∣ s → p ^ (r - 1) ∣ u + v → ¬ p ∣ t → 2 * p + 1 ≤ t →
    t % (2 * p) = 1 → t ^ r % (2 * p) = 1 → Odd t → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((u + v : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) →
    (p : ℤ) ^ (r - 1) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) →
    (2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = 1) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1.H4 := by
  intro h1 h2 h3 u v p r s t hu hv huv hp hp5 hr hr5 hrp hpd hs hpt ht hq heq
  obtain ⟨hps, hpr1, htge, htmod, htrmod, htodd, hst, htaylor, hwief, h2s⟩ :=
    h1 u v p r s t hu hv huv hp hp5 hr hr5 hrp hpd hs hpt ht hq heq
  rcases lt_or_gt_of_ne hrp with hlt | hgt
  · exact h3 u v p r s t hu hv huv hp hp5 hr hr5 hlt hpd hs hps hpr1 hpt htge htmod htrmod
      htodd hst hq htaylor hwief h2s heq
  · exact h2 u v p r s t hu hv huv hp hp5 hr hr5 hgt hpd hs hps hpr1 hpt htge htmod htrmod
      htodd hst hq htaylor hwief h2s heq

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1

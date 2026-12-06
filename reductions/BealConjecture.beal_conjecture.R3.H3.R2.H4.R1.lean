import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2
import Mathlib

/-!
# Unramified distinct-prime cyclotomic step: congruence obstructions and exponent ordering

Reduction BealConjecture.beal_conjecture.R3.H3.R2.H4.R1 of step
BealConjecture.beal_conjecture.R3.H3.R2.H4.

For distinct primes p, r >= 5 with p not dividing u + v, u + v = s ^ r, and
(u ^ p + v ^ p) / (u + v) = t ^ r where every prime dividing t satisfies 2 * p | q - 1:
- H1 establishes all elementary arithmetic obstructions: 2 <= s, 2 * p + 1 <= t,
  t % (2 * p) = 1, t ^ r % (2 * p) = 1, Odd t, s.Coprime t, not p | s,
  the Barlow-Abel Taylor congruence (s ^ r : Int) | t ^ r - p * u ^ (p - 1),
  and the 2-adic / mod-8 obstruction (2 | s -> 2 ^ r | u + v and t ^ r % 8 = p % 8).
- H2 isolates the subcase p < r carrying all proven obstructions.
- H3 isolates the subcase r < p carrying all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1

/-- Elementary arithmetic, coprimality, 2-adic, and Taylor congruence obstructions for any
unramified distinct-prime cyclotomic solution with p, r >= 5. -/
def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → r ≠ p → ¬ p ∣ u + v → u + v = s ^ r →
    1 < t → (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    (u ^ p + v ^ p) / (u + v) = t ^ r →
    2 ≤ s ∧ 2 * p + 1 ≤ t ∧ t % (2 * p) = 1 ∧ t ^ r % (2 * p) = 1 ∧
      Odd t ∧ s.Coprime t ∧ ¬ p ∣ s ∧
      ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) ∧
      (2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = p % 8)

/-- Unramified distinct-prime cyclotomic step with p < r and all proven obstructions. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → p < r → ¬ p ∣ u + v → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t ^ r % (2 * p) = 1 →
    Odd t → s.Coprime t → ¬ p ∣ s →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) →
    (2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = p % 8) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

/-- Unramified distinct-prime cyclotomic step with r < p and all proven obstructions. -/
def H3 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → r < p → ¬ p ∣ u + v → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t ^ r % (2 * p) = 1 →
    Odd t → s.Coprime t → ¬ p ∣ s →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) →
    (2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = p % 8) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2.H4 := by
  intro h1 h2 h3 u v p r s t hu hv huv hp hp5 hr hr5 hrp hnp hs ht hq heq
  obtain ⟨hs2, htge, htmod, htrmod, htodd, hst, hnps, htaylor, h2s⟩ :=
    h1 u v p r s t hu hv huv hp hp5 hr hr5 hrp hnp hs ht hq heq
  rcases lt_or_gt_of_ne hrp with hlt | hgt
  · exact h3 u v p r s t hu hv huv hp hp5 hr hr5 hlt hnp hs hs2 htge htmod htrmod htodd hst hnps
      hq htaylor h2s heq
  · exact h2 u v p r s t hu hv huv hp hp5 hr hr5 hgt hnp hs hs2 htge htmod htrmod htodd hst hnps
      hq htaylor h2s heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1

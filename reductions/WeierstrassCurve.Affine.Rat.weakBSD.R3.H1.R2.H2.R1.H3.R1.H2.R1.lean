import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H2_R1
-- Credit: @LiJiaHua1024

/-!
Splits the specialization of the weight-2 Hecke product identity into its three
elementary arithmetic consequences:
- `H1`: multiplicativity at coprime indices `a (m * n) = a m * a n`.
- `H2`: two-term Hecke recurrence at good primes `¬ p ∣ N`.
- `H3`: geometric one-term recurrence at bad primes `p ∣ N`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H2_R1

/-- Coprime multiplicativity from the Hecke product formula. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n

/-- Two-term Hecke recurrence at primes not dividing the level `N`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)

/-- One-term Hecke recurrence at primes dividing the level `N`. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H2 := by
  intro hmul hgood hbad a N h1 hprod
  exact ⟨hmul a N h1 hprod, hgood a N h1 hprod, hbad a N h1 hprod⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H2_R1

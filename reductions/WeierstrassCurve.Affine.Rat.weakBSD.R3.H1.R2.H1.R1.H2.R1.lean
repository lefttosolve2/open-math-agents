import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split the specialization of the weight-two Hecke product formula into its three
independent structural consequences: multiplicativity on coprime indices, the
good-prime Euler recurrence, and the bad-prime multiplicative recurrence.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H2_R1

/-- Multiplicativity of Hecke eigenvalues at coprime indices from the Hecke product formula. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n

/-- Prime-power Euler recurrence at primes not dividing the level N. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)

/-- Prime-power multiplicative recurrence at primes dividing the level N. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro hcop hgood hbad a N ha hm
  exact ⟨hcop a N ha hm, hgood a N ha hm, hbad a N ha hm⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H2_R1

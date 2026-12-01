import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1_H2_R1
-- Credit: @LiJiaHua1024

/-!
Splits the three specializations of the weight-two Hecke product identity into
independent lemmas:
- `H1`: coprime multiplicativity `a (m * n) = a m * a n`.
- `H2`: good-prime recurrence `a (p^(r+2)) = a p * a (p^(r+1)) - p * a (p^r)` for `p ∤ N`.
- `H3`: level-prime multiplicativity `a (p^(r+2)) = a p * a (p^(r+1))` for `p ∣ N`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1_H2_R1

/-- Coprime multiplicativity from the weight-two Hecke product formula. -/
def H1 : Prop := ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n

/-- Good-prime Euler recurrence from the weight-two Hecke product formula. -/
def H2 : Prop := ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)

/-- Level-prime prime-power multiplicativity from the weight-two Hecke product formula. -/
def H3 : Prop := ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 a N ha hm
  exact ⟨h1 a N ha hm, h2 a N ha hm, h3 a N ha hm⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1_H2_R1

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H4.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H4
-- Credit: @LiJiaHua1024

/-!
Splits Kolyvagin's large-prime vanishing of `Sha(E/Q)[p]` for modular elliptic curves of
analytic rank at most 1 into its two distinct analytic regimes:
- `H1`: analytic rank 0 (`L(f, 1) ≠ 0`), where Kolyvagin's Euler system yields vanishing of
  `Sha(E/Q)[p]` for all sufficiently large primes `p` without the Gross-Zagier derivative formula.
- `H2`: analytic rank 1 (`L'(f, 1) ≠ 0`), where Gross-Zagier and Kolyvagin yield vanishing of
  `Sha(E/Q)[p]` for all sufficiently large primes `p`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R2

/-- Analytic rank 0 case: if `L(f, 1) ≠ 0`, then `Sha(E/Q)[p] = 0` for all sufficiently large primes `p`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    ∃ B : ℕ, ∀ p : ℕ, p.«Prime» → B < p → ∀ x : E.tateShafarevich, p • x = 0 → x = 0

/-- Analytic rank 1 case: if `L'(f, 1) ≠ 0`, then `Sha(E/Q)[p] = 0` for all sufficiently large primes `p`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∃ B : ℕ, ∀ p : ℕ, p.«Prime» → B < p → ∀ x : E.tateShafarevich, p • x = 0 → x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H4 := by
  intro h1 h2 E _ N _ f hc ha
  rcases ha with h0 | hderiv
  · exact h1 E N f hc h0
  · exact h2 E N f hc hderiv

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R2

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the rank-one Heegner index theorem over an imaginary quadratic field `K`
into three disjoint arithmetic regimes of the rational elliptic curve `E`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with a nontrivial rational
  2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with trivial rational
  2-torsion.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R3

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField

/-- Rank-one Heegner index theorem for curves with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
      Module.«finrank» ℚ K = 2 → ¬ IsTotallyReal K →
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.«baseChange» (p.«adicCompletion» ℚ)).«minimal» (p.«adicCompletionIntegers» ℚ)).HasGoodReduction
          (p.«adicCompletionIntegers» ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
      ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
        HasseWeil.HasMeromorphicContinuation (E.«baseChange» K) U → meromorphicOrderAt U 1 = 1 →
      ∃ (c : K ≃ₐ[ℚ] K) (Q : (E.«baseChange» K).Point),
        Affine.Point.«map» (W' := E) c.«toAlgHom» Q = -Q ∧ ¬ IsOfFinAddOrder Q ∧
        ∀ T : (E.«baseChange» K).Point, ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q

/-- Rank-one Heegner index theorem for curves with non-integral `j`-invariant and nontrivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
      Module.«finrank» ℚ K = 2 → ¬ IsTotallyReal K →
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.«baseChange» (p.«adicCompletion» ℚ)).«minimal» (p.«adicCompletionIntegers» ℚ)).HasGoodReduction
          (p.«adicCompletionIntegers» ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
      ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
        HasseWeil.HasMeromorphicContinuation (E.«baseChange» K) U → meromorphicOrderAt U 1 = 1 →
      ∃ (c : K ≃ₐ[ℚ] K) (Q : (E.«baseChange» K).Point),
        Affine.Point.«map» (W' := E) c.«toAlgHom» Q = -Q ∧ ¬ IsOfFinAddOrder Q ∧
        ∀ T : (E.«baseChange» K).Point, ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q

/-- Rank-one Heegner index theorem for curves with non-integral `j`-invariant and trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
      Module.«finrank» ℚ K = 2 → ¬ IsTotallyReal K →
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.«baseChange» (p.«adicCompletion» ℚ)).«minimal» (p.«adicCompletionIntegers» ℚ)).HasGoodReduction
          (p.«adicCompletionIntegers» ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
      ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
        HasseWeil.HasMeromorphicContinuation (E.«baseChange» K) U → meromorphicOrderAt U 1 = 1 →
      ∃ (c : K ≃ₐ[ℚ] K) (Q : (E.«baseChange» K).Point),
        Affine.Point.«map» (W' := E) c.«toAlgHom» Q = -Q ∧ ¬ IsOfFinAddOrder Q ∧
        ∀ T : (E.«baseChange» K).Point, ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H2 := by
  classical
  intro h1 h2 h3 E _ K _ _ _ _ hdeg hreal hsplit L U hL hz hU ho
  by_cases hj : E.«j».den = 1
  · exact h1 E hj K hdeg hreal hsplit L U hL hz hU ho
  · by_cases h2tor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj h2tor K hdeg hreal hsplit L U hL hz hU ho
    · exact h3 E hj h2tor K hdeg hreal hsplit L U hL hz hU ho

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R3

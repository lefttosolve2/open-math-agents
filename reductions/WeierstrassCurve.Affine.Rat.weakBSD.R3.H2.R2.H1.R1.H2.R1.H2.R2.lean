import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the Gross-Zagier nonvanishing and anti-invariance modulo torsion step over an
imaginary quadratic Heegner field into three disjoint arithmetic regimes of `E / Q`
by integrality of `E.«j»` and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R2

open NumberField IsDedekindDomain WeierstrassCurve
open scoped NumberField

/-- Gross-Zagier nonvanishing and conjugation modulo torsion for curves with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
    E.«j».den = 1 →
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    ∃ (c : K ≃ₐ[ℚ] K) (P : (E.baseChange K).Point),
      ¬ IsOfFinAddOrder P ∧ IsOfFinAddOrder (Affine.Point.«map» (W' := E) c.«toAlgHom» P + P)

/-- Gross-Zagier nonvanishing and conjugation modulo torsion for curves with integral `j`-invariant and no rational 2-torsion. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
    E.«j».den = 1 →
    (¬ ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    ∃ (c : K ≃ₐ[ℚ] K) (P : (E.baseChange K).Point),
      ¬ IsOfFinAddOrder P ∧ IsOfFinAddOrder (Affine.Point.«map» (W' := E) c.«toAlgHom» P + P)

/-- Gross-Zagier nonvanishing and conjugation modulo torsion for curves with non-integral `j`-invariant. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
    E.«j».den ≠ 1 →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    ∃ (c : K ≃ₐ[ℚ] K) (P : (E.baseChange K).Point),
      ¬ IsOfFinAddOrder P ∧ IsOfFinAddOrder (Affine.Point.«map» (W' := E) c.«toAlgHom» P + P)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 E _ K _ _ _ _ hdeg hreal hsplit L U hL hz hU ho
  classical
  by_cases hj : E.«j».den = 1
  · by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
    · exact h1 E K hdeg hreal hsplit hj h2t L U hL hz hU ho
    · exact h2 E K hdeg hreal hsplit hj h2t L U hL hz hU ho
  · exact h3 E K hdeg hreal hsplit hj L U hL hz hU ho

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R2

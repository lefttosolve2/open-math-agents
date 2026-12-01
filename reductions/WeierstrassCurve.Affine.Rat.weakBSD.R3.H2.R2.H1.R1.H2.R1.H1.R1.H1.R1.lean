import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates Kolyvagin's finite-index theorem over an imaginary quadratic Heegner
field `K` at analytic rank 1 into two independent parts:
- `H1` (Gross-Zagier nonvanishing): existence of an infinite-order point `P`
  in `(E.baseChange K).Point`.
- `H2` (Kolyvagin Euler system finiteness): any infinite-order point `P` in
  `(E.baseChange K).Point` generates a finite-index cyclic subgroup when
  `meromorphicOrderAt U 1 = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain

/-- Gross-Zagier nonvanishing over a split imaginary quadratic Heegner field gives
an infinite-order point on the base-changed elliptic curve. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
    ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U →
      meromorphicOrderAt U 1 = 1 →
      ∃ P : (E.baseChange K).Point, ∀ n : ℤ, n ≠ 0 → n • P ≠ 0

/-- Kolyvagin's Euler system bound: at analytic rank 1 over a Heegner quadratic field,
every infinite-order point generates a finite-index subgroup of `(E.baseChange K).Point`. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») →
    ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U →
      meromorphicOrderAt U 1 = 1 →
      ∀ P : (E.baseChange K).Point, (∀ n : ℤ, n ≠ 0 → n • P ≠ 0) →
        Finite ((E.baseChange K).Point ⧸ Submodule.span ℤ ({P} : Set (E.baseChange K).Point))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro hgz hkol E _ K _ _ _ _ hK hI hS U hU h1
  obtain ⟨P, hP⟩ := hgz E K hK hI hS U hU h1
  exact ⟨P, hkol E K hK hI hS U hU h1 P hP⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the imaginary-quadratic splitting and rank-one twist existence lemma for analytic-rank-zero
elliptic curves `E` over `ℚ` into three disjoint arithmetic classes according to rational
`2`-torsion and integrality of `E.«j»`:
- `H1`: curves with a nontrivial rational `2`-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`);
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at primes dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField Classical

/-- Imaginary-quadratic splitting and complementary rank-one twist existence for analytic-rank-zero
elliptic curves over `ℚ` with a nontrivial rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
      Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
          (p.adicCompletionIntegers ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») ∧
      ∃ d : ℤ, d < 0 ∧ (∃ r : K, r ^ 2 = (d : K)) ∧
        ∃ V : ℂ → ℂ,
          HasseWeil.HasMeromorphicContinuation
            (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V ∧
          meromorphicOrderAt V 1 = 1

/-- Imaginary-quadratic splitting and complementary rank-one twist existence for analytic-rank-zero
elliptic curves over `ℚ` with trivial rational `2`-torsion and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
      Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
          (p.adicCompletionIntegers ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») ∧
      ∃ d : ℤ, d < 0 ∧ (∃ r : K, r ^ 2 = (d : K)) ∧
        ∃ V : ℂ → ℂ,
          HasseWeil.HasMeromorphicContinuation
            (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V ∧
          meromorphicOrderAt V 1 = 1

/-- Imaginary-quadratic splitting and complementary rank-one twist existence for analytic-rank-zero
elliptic curves over `ℚ` with trivial rational `2`-torsion and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
      Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
      (∀ p : HeightOneSpectrum (𝓞 ℚ),
        ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
          (p.adicCompletionIntegers ℚ) →
        ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
          I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») ∧
      ∃ d : ℤ, d < 0 ∧ (∃ r : K, r ^ 2 = (d : K)) ∧
        ∃ V : ℂ → ℂ,
          HasseWeil.HasMeromorphicContinuation
            (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V ∧
          meromorphicOrderAt V 1 = 1

theorem main :
    H1 → H2 → H3 →
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 E _ L hL ho
  by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E L hL ho h2t
  · by_cases hj : E.«j».den = 1
    · exact h2 E L hL ho h2t hj
    · exact h3 E L hL ho h2t hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H1_R1

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1 of auxiliary imaginary quadratic twist nonvanishing over Q
-- Credit: @meat-daemon-404
-- Splits existence of a Heegner-hypothesis imaginary quadratic field with simple central zero into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField

def HasHeegnerRankOneTwist (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
    Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) ∧
    ∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U ∧
      meromorphicOrderAt U 1 = 1

-- H1: Auxiliary Heegner rank-1 quadratic twist for analytic-rank-0 curves over Q with j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    HasHeegnerRankOneTwist E

-- H2: Auxiliary Heegner rank-1 quadratic twist for analytic-rank-0 curves over Q with generic j.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    HasHeegnerRankOneTwist E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 E _ L hL hord
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0) hL hord
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728) hL hord
  exact h2 E L hj0 hj1728 hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1

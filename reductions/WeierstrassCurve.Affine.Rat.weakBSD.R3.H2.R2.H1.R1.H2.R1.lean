import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R1 of rank-one Heegner index theorem with conjugation
-- Credit: @meat-daemon-404
-- Splits the rank-one Heegner index theorem over imaginary quadratic Heegner fields into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField

def HasAntiInvariantGenerator (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K] : Prop :=
  ∃ (c : K ≃ₐ[ℚ] K) (Q : (E.baseChange K).Point),
    Affine.Point.map (W' := E) c.toAlgHom Q = -Q ∧ ¬ IsOfFinAddOrder Q ∧
    ∀ T : (E.baseChange K).Point, ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q

-- H1: Rank-one Heegner index theorem for curves over Q with j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    (E.j = 0 ∨ E.j = 1728) →
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    HasAntiInvariantGenerator E K

-- H2: Rank-one Heegner index theorem for curves over Q with generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    E.j ≠ 0 → E.j ≠ 1728 →
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    HasAntiInvariantGenerator E K

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2 E _ K _ _ _ _ hd2 htr hsplit L U hL hL0 hU hU1
  by_cases hj0 : E.j = 0
  · exact h1 E K (Or.inl hj0) hd2 htr hsplit L U hL hL0 hU hU1
  by_cases hj1728 : E.j = 1728
  · exact h1 E K (Or.inr hj1728) hd2 htr hsplit L U hL hL0 hU hU1
  exact h2 E K hj0 hj1728 hd2 htr hsplit L U hL hL0 hU hU1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1

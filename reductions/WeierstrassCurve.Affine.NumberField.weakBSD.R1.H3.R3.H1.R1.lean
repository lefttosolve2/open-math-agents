import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H1
-- Credit: @LiJiaHua1024

/-! Split the Hasse-Weil meromorphic continuation conjecture for elliptic curves
over a number field `K` by the archimedean signature and CM structure of `K`
into three arithmetic regimes:
H1: totally real number fields (where modularity over `ℚ`, real quadratic, and
    cubic totally real fields as well as Taylor potential automorphy apply);
H2: CM number fields (where the 10-author CM potential automorphy theorem
    applies);
H3: mixed-signature non-CM number fields (the genuinely open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H1_R1

open NumberField

/-- Hasse-Weil meromorphic continuation over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H1 := by
  intro hreal hcm hmixed K _ _ _ E _
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E
    · exact hmixed K E hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H1_R1

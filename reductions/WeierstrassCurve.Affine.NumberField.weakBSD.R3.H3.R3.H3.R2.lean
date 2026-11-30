import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the higher analytic-rank upper bound (`2 ≤ meromorphicOrderAt L 1 →
meromorphicOrderAt L 1 ≤ Module.finrank ℤ E.Point`) over a number field `K` by
the archimedean signature of `K` into three arithmetic regimes:
H1: totally real number fields (where modularity over `ℚ` and real quadratic
    fields, Hilbert modular forms, and totally real potential automorphy apply);
H2: CM number fields (where the 10-author CM potential automorphy theorem and
    anticyclotomic Euler-system methods apply);
H3: mixed-signature non-CM number fields (the genuinely open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R2

open NumberField

/-- Higher analytic-rank upper bound over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

/-- Higher analytic-rank upper bound over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

/-- Higher analytic-rank upper bound over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    ¬ IsTotallyReal K → ¬ IsCMField K →
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H3 := by
  intro hreal hcm hmixed K _ _ _ E _ L hL hord
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E L hL hord
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E L hL hord
    · exact hmixed K E L hr hc hL hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R2

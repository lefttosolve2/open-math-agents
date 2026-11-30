import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R4.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R4.H1
-- Credit: @LiJiaHua1024

/-! Split the absence of a central pole (`0 ≤ meromorphicOrderAt L 1`) for
Hasse-Weil meromorphic continuations over a number field `K` by the archimedean
signature of `K` into three arithmetic regimes:
H1: totally real number fields (`IsTotallyReal K`), accessible via Hilbert
    modular forms and totally real potential automorphy;
H2: CM number fields (`IsCMField K`), accessible via the 10-author CM potential
    automorphy theorem;
H3: mixed-signature non-CM number fields (`¬ IsTotallyReal K`, `¬ IsCMField K`),
    the remaining open frontier outside both regimes. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H1_R1

open NumberField

/-- Absence of a pole at `s = 1` over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Absence of a pole at `s = 1` over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Absence of a pole at `s = 1` over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    ¬ IsTotallyReal K → ¬ IsCMField K →
    HasseWeil.HasMeromorphicContinuation E L →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4.H1 := by
  intro hreal hcm hmixed K _ _ _ E _ L hL
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E L hL
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E L hL
    · exact hmixed K E L hr hc hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H1_R1

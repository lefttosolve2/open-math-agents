import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Split Hasse-Weil meromorphic continuation for elliptic curves over
higher-degree number fields (`1 < Module.finrank ℚ K`) by the archimedean
signature of `K` into three arithmetic regimes:
H1: totally real number fields of degree `> 1` (accessible via Hilbert modular
    forms and totally real potential automorphy);
H2: CM number fields of degree `> 1` (accessible via the 10-author CM potential
    automorphy theorem);
H3: mixed-signature non-CM number fields of degree `> 1` (the remaining open
    frontier outside both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1

open NumberField

/-- Hasse-Weil meromorphic continuation over higher-degree totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over higher-degree CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over higher-degree mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H2 := by
  intro hreal hcm hmixed K _ _ _ E _ hdeg
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E hdeg
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E hdeg
    · exact hmixed K E hdeg hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1

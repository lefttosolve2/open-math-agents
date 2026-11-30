import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the cofinal dyadic ratio upper bound for the Hasse-Weil L-function
over a number field `K` by the archimedean signature of `K` into three
arithmetic regimes:
H1: totally real number fields (accessible via Hilbert modular forms and
    totally real potential automorphy);
H2: CM number fields (accessible via the 10-author CM potential automorphy
    theorem);
H3: mixed-signature non-CM number fields (the remaining open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R2

open Filter WeierstrassCurve NumberField
open scoped Topology

/-- Cofinal dyadic ratio upper bound over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (2 : ℝ) ^ Module.finrank ℤ E.Point *
      (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3

/-- Cofinal dyadic ratio upper bound over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (2 : ℝ) ^ Module.finrank ℤ E.Point *
      (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3

/-- Cofinal dyadic ratio upper bound over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    ¬ IsTotallyReal K → ¬ IsCMField K →
    HasseWeil.HasMeromorphicContinuation E L →
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (2 : ℝ) ^ Module.finrank ℤ E.Point *
      (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.H2 := by
  intro hreal hcm hmixed K _ _ _ E _ L hcont
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E L hcont
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E L hcont
    · exact hmixed K E L hr hc hcont

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R2

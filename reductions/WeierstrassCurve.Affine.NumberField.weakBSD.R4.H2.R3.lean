import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2
-- Credit: @LiJiaHua1024

/-! Split the Mordell-Weil parity conjecture over number fields (`R4.H2`) by the
arithmetic signature of the base number field `K`:
* `H1`: totally real number fields (`IsTotallyReal K`, including `ℚ`, where Hilbert
  potential modularity and Selmer-complex parity theorems apply);
* `H2`: CM number fields (`IsCMField K`, where potential automorphy over CM fields applies);
* `H3`: general number fields that are neither totally real nor CM. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R3

open NumberField

/-- Mordell-Weil parity for elliptic curves over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    IsTotallyReal K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = (Module.finrank ℤ E.Point : ℤ) % 2

/-- Mordell-Weil parity for elliptic curves over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    IsCMField K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = (Module.finrank ℤ E.Point : ℤ) % 2

/-- Mordell-Weil parity for elliptic curves over non-totally-real, non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    ¬ IsTotallyReal K → ¬ IsCMField K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = (Module.finrank ℤ E.Point : ℤ) % 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H2 := by
  intro hTR hCM hGen K _ _ _ E _ L hL m hm
  classical
  by_cases htr : IsTotallyReal K
  · exact hTR K E L htr hL m hm
  · by_cases hcm : IsCMField K
    · exact hCM K E L hcm hL m hm
    · exact hGen K E L htr hcm hL m hm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R3

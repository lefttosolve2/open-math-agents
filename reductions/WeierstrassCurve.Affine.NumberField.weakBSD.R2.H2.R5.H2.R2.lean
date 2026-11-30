import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2
-- Credit: @LiJiaHua1024

/-! Split the rank-1 half-unit logarithmic-derivative BSD band over an arbitrary
number field `K` by whether the elliptic curve `E` admits a nontrivial
`K`-rational 2-torsion point:
H1: rank-1 elliptic curves with a nontrivial `K`-rational 2-torsion point
    (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), admitting a `K`-rational
    2-isogeny where 2-descent and 2-Selmer parity apply directly;
H2: rank-1 elliptic curves with trivial `K`-rational 2-torsion
    (`∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0`), where the 2-division polynomial
    is irreducible over `K`. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R2

open Filter Topology

/-- The rank-1 half-unit logarithmic-derivative band for curves with nontrivial `K`-rational 2-torsion. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - 1| ≤ 1 / 2

/-- The rank-1 half-unit logarithmic-derivative band for curves with trivial `K`-rational 2-torsion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - 1| ≤ 1 / 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H2 := by
  intro htwo hnotwo K _ _ _ E _ L hL hr1
  classical
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact htwo K E L hL hr1 h2
  · refine hnotwo K E L hL hr1 ?_
    intro P hP
    by_contra hne
    exact h2 ⟨P, hne, hP⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R2

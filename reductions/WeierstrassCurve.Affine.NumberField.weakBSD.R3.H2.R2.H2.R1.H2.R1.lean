import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2

/-!
# Vanishing-derivative reduction for the BSD analytic-rank lower bound over number fields

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2`
(`Module.finrank ℤ E.Point ≤ meromorphicOrderAt L 1`) to local analytic continuation and vanishing
of the first `rk E(K)` derivatives of `L(E, s)` at `s = 1`, factoring out the complex-analytic
criterion translating vanishing iterated derivatives on a punctured neighborhood into a lower
bound on `meromorphicOrderAt`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1

open Filter
open scoped Topology

/-- If `L : ℂ → ℂ` agrees on `𝓝[≠] z₀` with a function `g` analytic at `z₀` whose derivatives
`iteratedDeriv j g z₀` vanish for all `j < r`, then `(r : WithTop ℤ) ≤ meromorphicOrderAt L z₀`. -/
def H1 : Prop :=
  ∀ (L g : ℂ → ℂ) (z₀ : ℂ) (r : ℕ),
    AnalyticAt ℂ g z₀ → L =ᶠ[𝓝[≠] z₀] g →
    (∀ j : ℕ, j < r → iteratedDeriv j g z₀ = 0) →
    (r : WithTop ℤ) ≤ meromorphicOrderAt L z₀

/-- Every meromorphic continuation `L` of `L(E, s)` agrees on `𝓝[≠] 1` with a function `g` analytic
at `1` whose derivatives of order `< Module.finrank ℤ E.Point` vanish at `1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ L =ᶠ[𝓝[≠] 1] g ∧
      ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j g 1 = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro hvan hderiv K _ _ _ E _ L hL
  obtain ⟨g, hg, hEq, hder⟩ := hderiv K E L hL
  exact hvan L g 1 (Module.finrank ℤ E.Point) hg hEq hder

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1

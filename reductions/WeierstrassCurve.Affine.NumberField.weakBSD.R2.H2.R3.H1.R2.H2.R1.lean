import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the global root-number parity conjecture over a number field `K` by
the presence or absence of a nontrivial `K`-rational 2-torsion point on `E`:
H1: elliptic curves with a nontrivial `K`-rational 2-torsion point (admitting a
    `K`-rational 2-isogeny, where 2-descent and 2-Selmer parity apply directly);
H2: elliptic curves with trivial `K`-rational 2-torsion (where the 2-division
    polynomial is irreducible over `K`, requiring Galois base-change or higher
    p-parity methods). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R1

open Filter Topology

/-- Global root-number parity for elliptic curves over `K` with a nontrivial `K`-rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (∃ P : E.Point, P ≠ 0 ∧ P + P = 0) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

/-- Global root-number parity for elliptic curves over `K` with trivial `K`-rational 2-torsion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (∀ P : E.Point, P + P = 0 → P = 0) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2.H2 := by
  intro htwo hnotwo K _ _ _ E _ L hL hfin Γ w hΓ hΓ0 hw heq
  classical
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ P + P = 0
  · exact htwo K E L hL hfin Γ w hΓ hΓ0 hw heq h2
  · refine hnotwo K E L hL hfin Γ w hΓ hΓ0 hw heq ?_
    intro P hPP
    by_contra hne
    exact h2 ⟨P, hne, hPP⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R1

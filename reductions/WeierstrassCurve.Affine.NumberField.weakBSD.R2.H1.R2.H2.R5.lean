import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R5 of theta-function small-x asymptotics
-- Credit: @meat-daemon-404
-- Splits theta-function small-x asymptotic expansion into CM j-invariants j in {0, 1728} (Deuring) and generic j-invariants.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R5

open Set Filter Topology Asymptotics

def HasThetaAsymptotic (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
  ∃ (k : ℕ) (b a : Fin k → ℂ), (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧
    ∀ r : ℝ, (θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
      =O[𝓝[>] 0] (fun x ↦ x ^ r)

-- H1: Theta-function small-x asymptotic expansion for elliptic curves with j-invariant 0 or 1728 (Deuring CM theory).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → HasThetaAsymptotic K E

-- H2: Theta-function small-x asymptotic expansion for elliptic curves with generic j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → HasThetaAsymptotic K E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj0 : E.j = 0
  · exact h1 K E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E (Or.inr hj1728)
  exact h2 K E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R5

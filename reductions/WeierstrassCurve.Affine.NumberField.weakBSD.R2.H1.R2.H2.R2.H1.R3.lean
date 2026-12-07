import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3 of degree-1 exponential theta decay near 0+
-- Credit: @meat-daemon-404
-- Splits rapid decay of the classical exponential theta series near 0+ for degree-1 fields into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3

open Complex Set MeasureTheory Asymptotics Filter
open scoped Topology

-- H1: Rapid decay near 0+ of the exponential theta series for degree-1 curves with j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    ∀ r : ℝ, (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ))
      =O[𝓝[>] 0] (fun x ↦ x ^ r)

-- H2: Rapid decay near 0+ of the exponential theta series for degree-1 curves with generic j.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    ∀ r : ℝ, (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ))
      =O[𝓝[>] 0] (fun x ↦ x ^ r)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd1 r
  by_cases hj0 : E.j = 0
  · exact h1 K E hd1 (Or.inl hj0) r
  by_cases hj1728 : E.j = 1728
  · exact h1 K E hd1 (Or.inr hj1728) r
  exact h2 K E hd1 hj0 hj1728 r

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3

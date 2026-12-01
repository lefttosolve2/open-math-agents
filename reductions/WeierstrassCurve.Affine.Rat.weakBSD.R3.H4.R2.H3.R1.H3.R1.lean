import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H3
-- Credit: @LiJiaHua1024

/-! Split the disk-growth and independent rational points certificate for
elliptic curves `E` over `ℚ` with a double central zero of their Hasse-Weil
L-function into three disjoint arithmetic regimes by integrality of the
`j`-invariant and rational `2`-torsion:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering curves with
  everywhere potentially good reduction (including all CM curves);
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with a nontrivial
  rational `2`-torsion point (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`),
  where explicit `2`-isogeny descent applies;
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with trivial rational
  `2`-torsion (`¬ ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), the generic
  potentially multiplicative regime. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1

/-- Disk-growth and independent points certificate for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    E.«j».den = 1 →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

/-- Disk-growth and independent points certificate for curves with non-integral `j`-invariant
and a nontrivial rational `2`-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    E.«j».den ≠ 1 → (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

/-- Disk-growth and independent points certificate for curves with non-integral `j`-invariant
and trivial rational `2`-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    E.«j».den ≠ 1 → (¬ ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1.H3 := by
  classical
  intro hInt hTors hNoTors E _ F hF hF0 hF1
  by_cases hj : E.«j».den = 1
  · exact hInt E F hj hF hF0 hF1
  · by_cases h2 : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
    · exact hTors E F hj h2 hF hF0 hF1
    · exact hNoTors E F hj h2 hF hF0 hF1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1

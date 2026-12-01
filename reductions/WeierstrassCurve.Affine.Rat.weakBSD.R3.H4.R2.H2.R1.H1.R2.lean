import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the modularity and local completed functional equation for elliptic
curves over `ℚ` into three arithmetic regimes by the integrality of the
j-invariant and the existence of a rational 2-torsion point:
H1: integral j-invariant (everywhere potentially good reduction, including CM
    curves and twisted potentially good curves);
H2: non-integral j-invariant with a rational 2-torsion point (potential
    multiplicative reduction with reducible mod-2 Galois representation);
H3: non-integral j-invariant without rational 2-torsion (potential
    multiplicative reduction in the generic irreducible mod-2 regime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R2

open Filter
open scoped Topology

/-- Analytic continuation, summability at 3, and completed reflection for curves with integral j-invariant. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ (F : ℂ → ℂ) (N e : ℕ), HasseWeil.HasAnalyticContinuation E F ∧ 0 < N ∧ e < 2 ∧
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 ∧
      let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z
      (fun z ↦ B (2 - z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ) ^ e * B z

/-- Analytic continuation, summability at 3, and completed reflection for non-integral j-invariant curves with rational 2-torsion. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (F : ℂ → ℂ) (N e : ℕ), HasseWeil.HasAnalyticContinuation E F ∧ 0 < N ∧ e < 2 ∧
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 ∧
      let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z
      (fun z ↦ B (2 - z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ) ^ e * B z

/-- Analytic continuation, summability at 3, and completed reflection for non-integral j-invariant curves without rational 2-torsion. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ (F : ℂ → ℂ) (N e : ℕ), HasseWeil.HasAnalyticContinuation E F ∧ 0 < N ∧ e < 2 ∧
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 ∧
      let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z
      (fun z ↦ B (2 - z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ) ^ e * B z

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1.H1 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj h2t
    · exact h3 E hj h2t

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R2

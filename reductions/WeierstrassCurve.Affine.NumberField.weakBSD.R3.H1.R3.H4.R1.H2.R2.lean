import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the cofinal weighted heat-sum boundedness over non-totally-real,
non-CM number fields by the parity of the field degree [K : Q]: even-degree
fields (including non-CM totally imaginary and quadratic-tower fields) versus
odd-degree fields (necessarily mixed-signature with real and complex places). -/

open Filter Topology Set Complex MeasureTheory Asymptotics NumberField

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R2

/-- Cofinal weighted exponential-sum boundedness at zero over even-degree non-totally-real, non-CM fields. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ¬ IsTotallyReal K → ¬ IsCMField K →
    Even (Module.finrank ℚ K) →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      (fun t : ℝ ↦ ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^m * (E.LFunction (n+1) : ℂ) *
        Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)

/-- Cofinal weighted exponential-sum boundedness at zero over odd-degree non-totally-real, non-CM fields. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ¬ IsTotallyReal K → ¬ IsCMField K →
    Odd (Module.finrank ℚ K) →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      (fun t : ℝ ↦ ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^m * (E.LFunction (n+1) : ℂ) *
        Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H2 := by
  intro heven hodd K _ _ _ E _ hnr hnc
  rcases Nat.even_or_odd (Module.finrank ℚ K) with he | ho
  · exact heven K E hnr hnc he
  · exact hodd K E hnr hnc ho

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R2

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

/-! Reduce the entire continuation, conductor-scaled functional equation, and strip
exponential growth bound for elliptic curves over arbitrary degree-one number fields to:
- `H1`: descent of the Hasse-Weil L-series on `Re s ≥ 3` from any degree-one number
  field `K` to an elliptic curve `E₀` defined over `ℚ`.
- `H2`: the entire continuation, reflection law, and strip exponential growth bound
  directly for elliptic curves defined over `ℚ`. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Interval

/-- Every elliptic curve over a degree-one number field has the same Hasse-Weil
L-series on the half-plane `3 ≤ Re s` as some elliptic curve over `ℚ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    ∃ (E₀ : WeierstrassCurve.Affine ℚ) (_ : E₀.IsElliptic),
      ∀ s : ℂ, 3 ≤ s.«re» → E.LSeries s = E₀.LSeries s

/-- Entire continuation, conductor-scaled reflection law, and strip exponential growth
between `Re s = -1` and `Re s = 3` for every elliptic curve over `ℚ`. -/
def H2 : Prop :=
  ∀ (E₀ : WeierstrassCurve.Affine ℚ) [E₀.IsElliptic],
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.«re» → F s = Gamma s * E₀.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.«re» ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.«exp» (D * |s.«im»|)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3.H2 := by
  intro h1 h2 K _ _ _ E _ hd
  obtain ⟨E₀, hE₀, hL⟩ := h1 K E hd
  let _ : E₀.IsElliptic := hE₀
  obtain ⟨A, ε, F, hA, hε, hF, hEq, hfe, M, hM, D, hgrowth⟩ := h2 E₀
  exact ⟨A, ε, F, hA, hε, hF,
    fun s hs ↦ (hEq s hs).trans (congrArg (Gamma s * ·) (hL s hs).symm),
    hfe, M, hM, D, hgrowth⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1

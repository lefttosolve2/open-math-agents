import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the analytic properties of the `d`-fold multiplicative convolution kernel
`W_d(t) = ∫_{ℝ^{d-1}} exp(-(t exp(-Σ u_i) + Σ exp(u_i))) du` into its three independent
analytical components:
- `H1`: Continuity of `W_d` on `(0, ∞)`.
- `H2`: Rapid (faster than every power) decay of `W_d(t)` on `(0, ∞)`.
- `H3`: Exact Mellin transform identity `HasMellin (fun t => (W_d t : ℂ)) s (Γ(s)^d)` for `Re s > 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology

/-- Continuity of the multiplicative convolution kernel `W_d` on `(0, ∞)`. -/
def H1 : Prop := ∀ d : ℕ, 1 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
  ContinuousOn W (Ioi 0)

/-- Rapid power decay of the multiplicative convolution kernel `W_d` on `(0, ∞)`. -/
def H2 : Prop := ∀ d : ℕ, 1 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)

/-- Exact Mellin transform `Γ(s)^d` of the multiplicative convolution kernel `W_d` on `Re s > 0`. -/
def H3 : Prop := ∀ d : ℕ, 1 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
  ∀ s : ℂ, 0 < s.«re» → HasMellin (fun t : ℝ ↦ (W t : ℂ)) s (Complex.Gamma s ^ d)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 d hd
  dsimp only
  exact ⟨h1 d hd, h2 d hd, h3 d hd⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1_H1_R1

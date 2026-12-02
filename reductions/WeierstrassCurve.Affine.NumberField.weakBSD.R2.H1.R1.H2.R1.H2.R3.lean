import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
import Mathlib

/-! Split the central-line Fourier functional equation for the logarithmic theta profile
by the parity of the Mordell-Weil rank, fixing the root number to +1 for curves of even
rank (even Fourier transform) and to -1 for curves of odd rank (odd Fourier transform). -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R3

open MeasureTheory
open scoped FourierTransform BigOperators

/-- For curves of even Mordell-Weil rank, the completed Fourier transform is even at an
appropriate positive scale (root number +1). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Even (Module.finrank ℤ E.«Point») →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 𝓕 (g c) (-y) = 𝓕 (g c) y

/-- For curves of odd Mordell-Weil rank, the completed Fourier transform is odd at an
appropriate positive scale (root number -1). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Odd (Module.finrank ℤ E.«Point») →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 𝓕 (g c) (-y) = -𝓕 (g c) y

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  rcases Nat.even_or_odd (Module.finrank ℤ E.«Point») with he | ho
  · obtain ⟨c, hc, hF⟩ := h1 K E he
    refine ⟨c, hc, 1, Or.inl rfl, fun y ↦ ?_⟩
    rw [one_mul]
    exact hF y
  · obtain ⟨c, hc, hF⟩ := h2 K E ho
    refine ⟨c, hc, -1, Or.inr rfl, fun y ↦ ?_⟩
    rw [neg_one_mul]
    exact hF y

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R3

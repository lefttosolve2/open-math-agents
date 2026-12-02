import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-! Split the exponential-rational theta reflection identity by the parity of the
Mordell-Weil rank, fixing the root number to +1 for curves of even rank and to -1 for
curves of odd rank and removing the existential sign choice from both subgoals. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2_H2_R2

open MeasureTheory
open scoped BigOperators

/-- For curves of even Mordell-Weil rank, the theta profile satisfies the positive-sign
reciprocal reflection identity on the exponential-rational grid x = exp(q). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Even (Module.finrank ℤ E.«Point») →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ c : ℝ, 0 < c ∧
      ∀ q : ℚ, θ (c / Real.«exp» (q : ℝ)) =
        (c : ℂ)⁻¹ * (Real.«exp» (q : ℝ) : ℂ) ^ 2 * θ (Real.«exp» (q : ℝ))

/-- For curves of odd Mordell-Weil rank, the theta profile satisfies the negative-sign
reciprocal reflection identity on the exponential-rational grid x = exp(q). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Odd (Module.finrank ℤ E.«Point») →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ c : ℝ, 0 < c ∧
      ∀ q : ℚ, θ (c / Real.«exp» (q : ℝ)) =
        -((c : ℂ)⁻¹ * (Real.«exp» (q : ℝ) : ℂ) ^ 2 * θ (Real.«exp» (q : ℝ)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  rcases Nat.even_or_odd (Module.finrank ℤ E.«Point») with he | ho
  · obtain ⟨c, hc, hq⟩ := h1 K E he
    refine ⟨c, hc, 1, Or.inl rfl, fun q ↦ ?_⟩
    rw [one_div]
    exact hq q
  · obtain ⟨c, hc, hq⟩ := h2 K E ho
    refine ⟨c, hc, -1, Or.inr rfl, fun q ↦ ?_⟩
    rw [neg_div, one_div, neg_mul, neg_mul]
    exact hq q

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2_H2_R2

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1_H2_R1
-- Credit: @LiJiaHua1024

/-!
Splits absolute summability of the Hasse-Weil Dirichlet series on `Re(s) > 3/2` into two
independent inputs:
- `H1`: Hasse-Weil plus divisor-type polynomial bound `‖E.LFunction n‖ ≤ C * n ^ (1/2 + ε)`
  for every `ε > 0`.
- `H2`: general Dirichlet-series abscissa criterion showing `LSeriesSummable f s` whenever
  `‖f n‖ ≤ C * n ^ α` and `α + 1 < Re(s)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1_H2_R1

/-- Polynomial growth bound of exponent `1/2 + ε` for the Hasse-Weil L-function coefficients. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (ε : ℝ), 0 < ε →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-- Absolute summability of a Dirichlet series from polynomial coefficient growth. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℂ) (s : ℂ) (α : ℝ), α + 1 < s.«re» →
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ α) →
    LSeriesSummable f s

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1.H2 := by
  intro h1 h2 E _ s hs
  have hε : (0 : ℝ) < (s.«re» - 3 / 2) / 2 := by linarith
  obtain ⟨C, hC⟩ := h1 E ((s.«re» - 3 / 2) / 2) hε
  exact h2 (fun n : ℕ ↦ (E.LFunction n : ℂ)) s ((1 / 2 : ℝ) + (s.«re» - 3 / 2) / 2)
    (by linarith) ⟨C, hC⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1_H2_R1

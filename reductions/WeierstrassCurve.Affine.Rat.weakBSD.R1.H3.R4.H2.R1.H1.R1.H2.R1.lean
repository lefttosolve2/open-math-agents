import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H2_R1
-- Credit: @LiJiaHua1024

/-!
Splits absolute convergence of the Hasse-Weil L-series on the half-plane `3 / 2 < s.«re»`
into two independent inputs:
- `H1`: the Hasse-Weil and divisor-function bound `‖(E.LFunction n : ℂ)‖ ≤ C * n ^ (1 / 2 + ε)`
  for every `ε > 0`.
- `H2`: the general Dirichlet-series abscissa criterion showing that any sequence with
  `‖a n‖ ≤ C * n ^ (1 / 2 + ε)` for some `0 < ε < s.«re» - 3 / 2` is `LSeriesSummable` at `s`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H2_R1

/-- Hasse-Weil and divisor-function growth bound on the Hasse-Weil L-function coefficients. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (ε : ℝ), 0 < ε →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- Polynomial coefficient growth with exponent `1 / 2 + ε` below `s.«re» - 1` implies `LSeriesSummable`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ), 3 / 2 < s.«re» →
    ∀ ε : ℝ, 0 < ε → ε < s.«re» - 3 / 2 →
      ∀ C : ℝ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) →
        LSeriesSummable a s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1.H2 := by
  intro hbound hconv E _ s hs
  have hε : (0 : ℝ) < (s.«re» - 3 / 2) / 2 := by linarith
  have hεlt : (s.«re» - 3 / 2) / 2 < s.«re» - 3 / 2 := by linarith
  obtain ⟨C, hC⟩ := hbound E ((s.«re» - 3 / 2) / 2) hε
  exact hconv (fun n : ℕ ↦ (E.LFunction n : ℂ)) s hs ((s.«re» - 3 / 2) / 2) hε hεlt C hC

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H2_R1

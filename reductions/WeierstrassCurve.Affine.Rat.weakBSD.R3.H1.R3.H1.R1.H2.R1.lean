import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split absolute convergence of the Dirichlet series in the half-plane Re(s) > 3/2
into the far half-plane Re(s) > 5/2 (where the elementary divisor bound d(n) <= n
suffices for p-series comparison) and the intermediate strip 3/2 < Re(s) <= 5/2
(where a sub-polynomial divisor bound d(n) = O_eps(n^eps) is required).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H2_R1

/-- Absolute convergence in the far half-plane Re(s) > 5/2. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ), (5 / 2 : ℝ) < s.«re» →
    (∀ n : ℕ, 0 < n → ‖a n‖ ≤
      (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) →
    LSeriesSummable a s

/-- Absolute convergence in the intermediate strip 3/2 < Re(s) <= 5/2. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ), (3 / 2 : ℝ) < s.«re» → s.«re» ≤ (5 / 2 : ℝ) →
    (∀ n : ℕ, 0 < n → ‖a n‖ ≤
      (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) →
    LSeriesSummable a s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H2 := by
  intro hfar hstrip a s hs hbound
  by_cases h52 : (5 / 2 : ℝ) < s.«re»
  · exact hfar a s h52 hbound
  · exact hstrip a s hs (le_of_not_gt h52) hbound

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H2_R1

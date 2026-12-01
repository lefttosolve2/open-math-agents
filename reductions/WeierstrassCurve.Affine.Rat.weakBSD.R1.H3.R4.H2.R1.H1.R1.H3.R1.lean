import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1
import Mathlib

-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H3_R1

/-- Hecke Mellin transform agreement on the half-plane Re(s) > 2 where the cusp-form L-series
converges absolutely term by term from matching q-expansion coefficients. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).«coeff» n = (E.LFunction n : ℂ)) →
    ∀ s : ℂ, 2 < s.«re» → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s

/-- Identity principle extending equality between the entire Hecke L-function and E.LSeries
from Re(s) > 2 to the full region of absolute convergence Re(s) > 3/2. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ s : ℂ, 3 / 2 < s.«re» → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    (∀ s : ℂ, 2 < s.«re» → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s) →
    ∀ s : ℂ, 3 / 2 < s.«re» → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1.H3 := by
  intro h1 h2 E _ N _ f hc hsum s hs
  exact h2 E N f hsum (h1 E N f hc) s hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1_H3_R1

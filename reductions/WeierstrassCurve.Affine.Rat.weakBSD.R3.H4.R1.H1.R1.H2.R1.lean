import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1
import Mathlib

-- Reduction of step H2 of R3 H4 R1 H1 R1 (higher-rank BSD lower bound)
-- Credit: @LiJiaHua1024

/-! Split the higher-rank BSD algebraic rank lower bound (`r ≤ Module.finrank ℤ E.Point`
for elliptic curves E over ℚ with analytic rank `r ≥ 2`) by parity of the analytic rank
(equivalently, by global root number w(E) = (-1)^r):
H1: Even analytic rank (`Even r`, root number +1, i.e., `r ∈ {2, 4, 6, ...}`).
H2: Odd analytic rank (`Odd r`, root number -1, i.e., `r ∈ {3, 5, 7, ...}`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1_H2_R1

/-- Higher-rank BSD lower bound for elliptic curves over ℚ with even analytic rank `r ≥ 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → Even r → meromorphicOrderAt L 1 = r →
    r ≤ Module.finrank ℤ E.Point

/-- Higher-rank BSD lower bound for elliptic curves over ℚ with odd analytic rank `r ≥ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → Odd r → meromorphicOrderAt L 1 = r →
    r ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1.H2 := by
  intro heven hodd E _ L r hL hr hord
  rcases Nat.even_or_odd r with h | h
  · exact heven E L r hL hr h hord
  · exact hodd E L r hL hr h hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1_H2_R1

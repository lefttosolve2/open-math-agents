import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the rank parity theorem at analytic order `r ≥ 2` for elliptic curves
`E` over `ℚ` according to the parity of the analytic order `r` (equivalently
the global root number `w(E) = +1` versus `w(E) = -1`):
- `H1`: even analytic order `r ≥ 2` (`r % 2 = 0`, root number `+1`), where the
  Mordell–Weil rank `Module.finrank ℤ E.Point` is even;
- `H2`: odd analytic order `r ≥ 2` (`r % 2 = 1`, root number `-1`), where the
  Mordell–Weil rank `Module.finrank ℤ E.Point` is odd. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R2

/-- Even-rank parity at even analytic order `r ≥ 2` (root number `+1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    r % 2 = 0 → Module.finrank ℤ E.Point % 2 = 0

/-- Odd-rank parity at odd analytic order `r ≥ 2` (root number `-1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    r % 2 = 1 → Module.finrank ℤ E.Point % 2 = 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1.H1 := by
  intro heven hodd E _ L r hL hr hord
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hr0 : r % 2 = 0 := by omega
    rw [hr0]
    exact heven E L r hL hr hord hr0
  · have hr1 : r % 2 = 1 := by omega
    rw [hr1]
    exact hodd E L r hL hr hord hr1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R2

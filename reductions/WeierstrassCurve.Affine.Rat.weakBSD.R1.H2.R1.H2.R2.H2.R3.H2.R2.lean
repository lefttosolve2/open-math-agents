import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the 2-primary Selmer parity comparison (Dokchitser-Dokchitser) by the parity of the
analytic order `a` at `s = 1` (corresponding to global root number `+1` versus `-1`):
- `H1`: even analytic order (`a % 2 = 0`), forcing the 2-primary Selmer corank
  `Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)` to be even;
- `H2`: odd analytic order (`a % 2 = 1`), forcing the 2-primary Selmer corank
  `Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)` to be odd.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H2_R2

/-- Even-order branch of the 2-primary Selmer parity comparison (`a % 2 = 0`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    a % 2 = 0 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = 0

/-- Odd-order branch of the 2-primary Selmer parity comparison (`a % 2 = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    a % 2 = 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro heven hodd E _ L a hL ha
  by_cases h0 : a % 2 = 0
  · exact Eq.trans h0 (Eq.symm (heven E L a hL ha h0))
  · have h1 : a % 2 = 1 := by omega
    exact Eq.trans h1 (Eq.symm (hodd E L a hL ha h1))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H2_R2

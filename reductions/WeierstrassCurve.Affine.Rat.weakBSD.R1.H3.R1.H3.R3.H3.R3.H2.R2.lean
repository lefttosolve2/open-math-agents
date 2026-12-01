import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H2_R2
-- Credit: @LiJiaHua1024

/-!
Splits the 2-primary Selmer parity comparison `(r + c) % 2 = a % 2` into two
independent parity statements:
- `H1`: evenness of the 2-primary Tate-Shafarevich corank `c` (`c % 2 = 0`).
- `H2`: the Mordell-Weil parity conjecture comparing the algebraic rank `r` to the
  analytic vanishing order `a` (`r % 2 = a % 2`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H2_R2

/-- Evenness of the asymptotic 2-primary Tate-Shafarevich corank. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ c m : ℕ,
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
      c % 2 = 0

/-- Parity agreement between the Mordell-Weil rank and the analytic order of vanishing. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    ∀ a r : ℕ,
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      0 < T → D = 2 ^ r * T →
      r % 2 = a % 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3.H2 := by
  intro h1 h2 E _ N _ f hc D T s a r c m hvan hne hT hD htail
  have hc_even : c % 2 = 0 := h1 E c m htail
  have hr_par : r % 2 = a % 2 := h2 E N f hc a r hvan hne hT hD
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H2_R2

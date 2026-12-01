import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H3
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank one case of weak BSD (`L(f, 1) = 0`, `L'(f, 1) ≠ 0` implies `r + c = 1`)
into the three classical Gross-Zagier and Kolyvagin ingredients:
- `H1`: Gross-Zagier lower bound (`1 ≤ r`, existence of a non-torsion Heegner point).
- `H2`: Kolyvagin upper bound on the Mordell-Weil rank (`r ≤ 1`).
- `H3`: Kolyvagin finiteness of the 2-primary Tate-Shafarevich group (`c = 0`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H3_R2

/-- Gross-Zagier rank lower bound at analytic order one: `1 ≤ r`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∀ r : ℕ, 0 < T → D = 2 ^ r * T → 1 ≤ r

/-- Kolyvagin rank upper bound at analytic order one: `r ≤ 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∀ r : ℕ, 0 < T → D = 2 ^ r * T → r ≤ 1

/-- Kolyvagin 2-primary Sha finiteness at analytic order one: `c = 0`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∀ c m : ℕ, (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → c = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4.H3 := by
  intro h1 h2 h3 E _ N _ f hf
  dsimp only
  intro hL0 hL1 r c m hT hD hs
  have hr1 : 1 ≤ r := h1 E N f hf hL0 hL1 r hT hD
  have hr2 : r ≤ 1 := h2 E N f hf hL0 hL1 r hT hD
  have hc : c = 0 := h3 E N f hf hL0 hL1 c m hs
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H3_R2

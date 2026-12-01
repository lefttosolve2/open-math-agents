import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R5
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R5.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R5.H2
-- Credit: @LiJiaHua1024

/-!
Splits the single-level finite-descent lower-order vanishing bound into three disjoint
analytic rank regimes at the central point `s = 1`:
- `H1`: analytic rank 0 (`L(f, 1) ≠ 0`, Kolyvagin rank-0 regime).
- `H2`: analytic rank 1 (`L(f, 1) = 0` and `deriv L(f, 1) ≠ 0`, Gross-Zagier / Kolyvagin rank-1 regime).
- `H3`: higher analytic rank (`L(f, 1) = 0` and `deriv L(f, 1) = 0`, analytic order at least 2).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R5_H2_R1

/-- Analytic rank 0 regime (`L(f, 1) ≠ 0`) for the single-level finite-descent lower-order vanishing bound. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let v := fun j : ℕ => iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1
    ∃ m j, (∀ i < j, v i = 0) ∧ 0 < D * s (m + 1) ∧ D * s (m + 1) ≤ (2 ^ j * T) * s m

/-- Analytic rank 1 regime (`L(f, 1) = 0` and `deriv L(f, 1) ≠ 0`) for the single-level finite-descent lower-order vanishing bound. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let v := fun j : ℕ => iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1
    ∃ m j, (∀ i < j, v i = 0) ∧ 0 < D * s (m + 1) ∧ D * s (m + 1) ≤ (2 ^ j * T) * s m

/-- Higher analytic rank regime (`L(f, 1) = 0` and `deriv L(f, 1) = 0`) for the single-level finite-descent lower-order vanishing bound. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let v := fun j : ℕ => iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1
    ∃ m j, (∀ i < j, v i = 0) ∧ 0 < D * s (m + 1) ∧ D * s (m + 1) ≤ (2 ^ j * T) * s m

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R5.H2 := by
  intro h0 h1 h2 E _ N _ f hf
  classical
  by_cases hL0 : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0
  · by_cases hL1 : deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0
    · exact h2 E N f hf hL0 hL1
    · exact h1 E N f hf hL0 hL1
  · exact h0 E N f hf hL0

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R5_H2_R1

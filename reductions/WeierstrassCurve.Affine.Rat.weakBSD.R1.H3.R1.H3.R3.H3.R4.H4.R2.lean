import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4
-- Credit: @LiJiaHua1024

/-!
Splits the higher-order (`a ≥ 2`) rank-plus-Sha-corank identity `r + c = a`
into the two classical one-sided BSD comparison inequalities:
- `H1`: upper bound `r + c ≤ a` (the analytic order bounds the 2-primary Selmer
  corank from above).
- `H2`: lower bound `a ≤ r + c` (a central zero of order `a` forces 2-primary
  Selmer corank at least `a`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R2

/-- Upper bound `r + c ≤ a` for analytic order at least two. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (α := E.«Point») 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.«Point») 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a : ℕ, 2 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
        (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → r + c ≤ a

/-- Lower bound `a ≤ r + c` for analytic order at least two. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (α := E.«Point») 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.«Point») 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a : ℕ, 2 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
        (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → a ≤ r + c

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4.H4 := by
  intro hle hge E _ N _ f hmatch
  dsimp only
  intro a ha hvan hne r c m hT hD hs
  exact le_antisymm
    (hle E N f hmatch a ha hvan hne r c m hT hD hs)
    (hge E N f hmatch a ha hvan hne r c m hT hD hs)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R2

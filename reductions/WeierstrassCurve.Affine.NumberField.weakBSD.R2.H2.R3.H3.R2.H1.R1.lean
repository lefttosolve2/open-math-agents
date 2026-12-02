import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R2.H1
-- Credit: @LiJiaHua1024

/-!
# Torsion-free quotient and two-torsion decomposition for the two-descent index

Splits the ground-field two-descent index identity for an elliptic curve over a number field
into two independent algebraic-arithmetic inputs:
1. `H1`: factoring the weak Mordell-Weil index through the torsion-free quotient and the
   rational two-torsion subgroup.
2. `H2`: identifying the mod-two index of the torsion-free Mordell-Weil quotient with
   two to the algebraic rank.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2_H1_R1

/-- The weak Mordell-Weil index factors as the mod-two index of the torsion-free quotient
times the order of the rational two-torsion subgroup. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (α := E.«Point») 2).«range») =
      Nat.card
        ((E.«Point» ⧸ Submodule.torsion ℤ E.«Point») ⧸
          (nsmulAddMonoidHom (α := E.«Point» ⧸ Submodule.torsion ℤ E.«Point») 2).«range») *
        Nat.card (nsmulAddMonoidHom (α := E.«Point») 2).«ker»

/-- The mod-two index of the torsion-free Mordell-Weil quotient equals two to the rank. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Nat.card
      ((E.«Point» ⧸ Submodule.torsion ℤ E.«Point») ⧸
        (nsmulAddMonoidHom (α := E.«Point» ⧸ Submodule.torsion ℤ E.«Point») 2).«range») =
      2 ^ Module.finrank ℤ E.«Point»

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2.H1 := by
  intro hsplit hfree K _ _ _ E _
  exact (hsplit K E).trans
    (congrArg (· * Nat.card (nsmulAddMonoidHom (α := E.«Point») 2).«ker») (hfree K E))

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2_H1_R1

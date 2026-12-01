import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H1
-- Credit: @LiJiaHua1024

/-!
Decouples the analytic-rank-zero cardinality identity `Nat.card (E.Point ⧸ U) * Nat.card V = 1`
into Mordell-Weil quotient triviality (split by integrality of the `j`-invariant) and
triviality of the infinitely 2-divisible 2-torsion subgroup of the Tate-Shafarevich group:
- `H1`: integral `j`-invariant (`E.«j».den = 1`) and `L(f, 1) ≠ 0` imply `Nat.card (E.Point ⧸ U) = 1`.
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`) and `L(f, 1) ≠ 0` imply `Nat.card (E.Point ⧸ U) = 1`.
- `H3`: `L(f, 1) ≠ 0` implies `Nat.card V = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H1_R2

/-- Mordell-Weil 2-Selmer quotient triviality at analytic rank zero for integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    E.«j».den = 1 →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Nat.card (E.Point ⧸ U) = 1

/-- Mordell-Weil 2-Selmer quotient triviality at analytic rank zero for non-integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    E.«j».den ≠ 1 →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Nat.card (E.Point ⧸ U) = 1

/-- Triviality of the infinitely 2-divisible 2-torsion subgroup of `Ш` at analytic rank zero. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Nat.card V = 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2.H1 := by
  intro hU_int hU_nonint hV E _ N _ f hmatch
  dsimp only
  intro hL
  have hU : Nat.card (E.Point ⧸
      ((nsmulAddMonoidHom (α := E.Point) 2).range ⊔
        ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker)) = 1 := by
    by_cases hj : E.«j».den = 1
    · exact hU_int E N f hmatch hj hL
    · exact hU_nonint E N f hmatch hj hL
  rw [hU, hV E N f hmatch hL, mul_one]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H1_R2

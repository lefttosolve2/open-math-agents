import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank-one Gross-Zagier-Kolyvagin cardinality identity
`Nat.card (E.Point ⧸ U) * Nat.card V = 2` into its two independent arithmetic factors:
- `H1`: Mordell-Weil rank-one quotient cardinality `Nat.card (E.Point ⧸ U) = 2`.
- `H2`: Triviality of the infinitely 2-divisible subgroup of `Ш[2]`, `Nat.card V = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H2_R2

/-- Mordell-Weil factor in analytic rank one: `E(ℚ)` modulo `2 E(ℚ) + E(ℚ)[2^∞]` has order 2. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Nat.card (E.Point ⧸ U) = 2

/-- Tate-Shafarevich factor in analytic rank one: no nonzero element of `Ш[2]` is infinitely 2-divisible. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Nat.card V = 1

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2.H2 := by
  intro hMW hSha E _ N _ f hmatch U V hL0 hL1
  have h1 : Nat.card (E.Point ⧸ U) = 2 := hMW E N f hmatch hL0 hL1
  have h2 : Nat.card V = 1 := hSha E N f hmatch hL0 hL1
  calc
    Nat.card (E.Point ⧸ U) * Nat.card V = 2 * 1 := by rw [h1, h2]
    _ = 2 := mul_one 2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H2_R2

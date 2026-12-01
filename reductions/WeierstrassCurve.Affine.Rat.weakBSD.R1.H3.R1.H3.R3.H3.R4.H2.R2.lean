import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H2
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank zero case of weak BSD (nonvanishing of `L(f, 1)` implies `r + c = 0`)
into its two independent Kolyvagin components:
- `H1`: Mordell-Weil finiteness (`r = 0`) when `L(f, 1) ≠ 0`.
- `H2`: Finiteness of the 2-primary Tate-Shafarevich group (`c = 0`) when `L(f, 1) ≠ 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R2

/-- Analytic rank zero Mordell-Weil finiteness: `L(f, 1) ≠ 0` forces algebraic 2-rank `r = 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    ∀ r : ℕ, 0 < T → D = 2 ^ r * T → r = 0

/-- Analytic rank zero 2-primary Sha finiteness: `L(f, 1) ≠ 0` forces 2-primary Sha corank `c = 0`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    ∀ c m : ℕ, (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → c = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4.H2 := by
  intro h1 h2 E _ N _ f hf
  dsimp only
  intro hL r c m hT hD hs
  have hr : r = 0 := h1 E N f hf hL r hT hD
  have hc : c = 0 := h2 E N f hf hL c m hs
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R2

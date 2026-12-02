import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the lower bound on the order of vanishing of `L(f, s)` at `s = 1` (allowing
an error of one relative to the dyadic descent corank `r`) into three order regimes:
- `H1`: vanishing of `L(f, 1)` when `1 < r` (`j = 0`).
- `H2`: vanishing of `deriv L(f, 1)` when `2 < r` (`j = 1`).
- `H3`: higher-order vanishing of `iteratedDeriv j L(f, 1)` for `2 ≤ j` and `j + 1 < r`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R2

/-- Order-0 vanishing: when the dyadic descent corank satisfies `1 < r`, `L(f, 1) = 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.«log» 2 (Nat.card (E.«Point» ⧸ U) * Nat.card V)
    1 < r → ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0

/-- Order-1 vanishing: when the dyadic descent corank satisfies `2 < r`, `L'(f, 1) = 0`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.«log» 2 (Nat.card (E.«Point» ⧸ U) * Nat.card V)
    2 < r → deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

/-- Higher-order vanishing: for `2 ≤ j` with `j + 1 < r`, the `j`-th derivative vanishes at `1`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.«log» 2 (Nat.card (E.«Point» ⧸ U) * Nat.card V)
    ∀ j : ℕ, 2 ≤ j → j + 1 < r →
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1.H3 := by
  intro h0 h1 hge E _ N _ f hc U V r j hj
  rcases j with _ | _ | j
  · rw [iteratedDeriv_zero]
    exact h0 E N f hc hj
  · rw [Nat.zero_add, iteratedDeriv_one]
    exact h1 E N f hc hj
  · exact hge E N f hc (j + 1 + 1) (Nat.le_add_left 2 j) hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R2

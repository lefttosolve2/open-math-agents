import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4
-- Credit: @LiJiaHua1024

/-!
Splits the higher-order (`a ≥ 2`) lower bound `2^a ≤ |E(ℚ)/U| * |V|` on the
2-primary Selmer descent product into three disjoint analytic rank regimes:
- `H1`: exact analytic rank `a = 2` (the first open even-rank regime).
- `H2`: exact analytic rank `a = 3` (the first open odd-rank regime).
- `H3`: analytic rank `a ≥ 4` (the general high-rank regime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R2

/-- Analytic rank two lower bound on the 2-primary descent product. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    (∀ j < 2, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 2 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    2 ^ 2 ≤ Nat.card (E.«Point» ⧸ U) * Nat.card V

/-- Analytic rank three lower bound on the 2-primary descent product. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    (∀ j < 3, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 3 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    2 ^ 3 ≤ Nat.card (E.«Point» ⧸ U) * Nat.card V

/-- Analytic rank at least four lower bound on the 2-primary descent product. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ∀ a : ℕ, 4 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      2 ^ a ≤ Nat.card (E.«Point» ⧸ U) * Nat.card V

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2.H4 := by
  intro h2 h3 h4 E _ N _ f hmatch
  dsimp only
  intro a ha hvan hne
  rcases Nat.eq_or_lt_of_le ha with rfl | ha3
  · exact h2 E N f hmatch hvan hne
  · rcases Nat.eq_or_lt_of_le ha3 with rfl | ha4
    · exact h3 E N f hmatch hvan hne
    · exact h4 E N f hmatch a ha4 hvan hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R2

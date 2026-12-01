import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H3
-- Credit: @LiJiaHua1024

/-!
Splits the higher-order upper bound on the 2-primary Selmer corank (`a ≥ 2`) into three
regimes by the central order of vanishing `a` of `L(f, s)` at `s = 1`:
- `H1`: analytic rank `a = 2` (the minimal higher-rank even root-number case).
- `H2`: higher even analytic rank (`Even a` with `4 ≤ a`, even root number).
- `H3`: higher odd analytic rank (`Odd a` with `3 ≤ a`, odd root number).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H3_R1

/-- Upper bound for analytic rank `a = 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    (∀ j < 2, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 2 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Nat.card (E.Point ⧸ U) * Nat.card V ≤ 2 ^ 2

/-- Upper bound for higher even analytic rank (`Even a`, `4 ≤ a`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ∀ a : ℕ, Even a → 4 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Nat.card (E.Point ⧸ U) * Nat.card V ≤ 2 ^ a

/-- Upper bound for higher odd analytic rank (`Odd a`, `3 ≤ a`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ∀ a : ℕ, Odd a → 3 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Nat.card (E.Point ⧸ U) * Nat.card V ≤ 2 ^ a

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2.H3 := by
  intro h2 heven hodd E _ N _ f hmatch
  dsimp only
  intro a ha hlo hne
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · by_cases ha2 : a = 2
    · subst ha2
      exact h2 E N f hmatch hlo hne
    · obtain ⟨k, hk⟩ := ha_even
      have ha4 : 4 ≤ a := by omega
      exact heven E N f hmatch a ⟨k, hk⟩ ha4 hlo hne
  · obtain ⟨k, hk⟩ := ha_odd
    have ha3 : 3 ≤ a := by omega
    exact hodd E N f hmatch a ⟨k, hk⟩ ha3 hlo hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H3_R1

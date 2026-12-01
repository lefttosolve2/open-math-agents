import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H3
-- Credit: @LiJiaHua1024

/-! Split the lower bound on the order of vanishing at `s = 1` of the modular
Hecke L-function `ModularForm.L (two_pos : (0 : ℤ) < 2) f` below the
2-Selmer corank `rk E(ℚ) + log₂ #V` into three arithmetic regimes by derivative
order `j` and parity of the modular level `N`:
H1: central value vanishing (`j = 0`, i.e., `L(f, 1) = 0` whenever the 2-Selmer
    corank is positive);
H2: higher derivatives (`0 < j`) for even modular level (`Even N`);
H3: higher derivatives (`0 < j`) for odd modular level (`Odd N`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H3_R1

/-- Central value vanishing (`j = 0`) when `rk E(ℚ) + log₂ #V > 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    0 < Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

/-- Vanishing of higher derivatives (`0 < j`) below `rk E(ℚ) + log₂ #V` at even level `N`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    Even N →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∀ j : ℕ, 0 < j → j < Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

/-- Vanishing of higher derivatives (`0 < j`) below `rk E(ℚ) + log₂ #V` at odd level `N`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    Odd N →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∀ j : ℕ, 0 < j → j < Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2.H3 := by
  classical
  intro h1 h2 h3 E hE N hN f hc V j hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact h1 E N f hc hj
  · rcases Nat.even_or_odd N with hNeven | hNodd
    · exact h2 E N f hc hNeven j hjpos hj
    · exact h3 E N f hc hNodd j hjpos hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H3_R1

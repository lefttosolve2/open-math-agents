import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the higher-rank weak BSD upper bound (`rk E(ℚ) ≤ n` for analytic
rank `n ≥ 2` read off the Hecke L-function of a matching weight-two cusp form)
by the parity of the analytic rank `n` (corresponding to the global root number
`w(E) = (-1)^n`):
H1: even analytic rank `n ≥ 2` (root number `+1`, even-parity BSD regime);
H2: odd analytic rank `n ≥ 2` (root number `-1`, odd-parity BSD regime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R3

/-- Higher-rank weak BSD upper bound for even analytic rank `n ≥ 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n → Even n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Module.finrank ℤ E.Point ≤ n

/-- Higher-rank weak BSD upper bound for odd analytic rank `n ≥ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n → Odd n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Module.finrank ℤ E.Point ≤ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H3 := by
  intro heven hodd E _ N _ f hq n hn hzero hnz
  rcases Nat.even_or_odd n with he | ho
  · exact heven E N f hq n hn he hzero hnz
  · exact hodd E N f hq n hn ho hzero hnz

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R3

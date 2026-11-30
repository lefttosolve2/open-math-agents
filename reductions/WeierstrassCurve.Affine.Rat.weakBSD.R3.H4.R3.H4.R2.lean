import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H4.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H4
-- Credit: @LiJiaHua1024

/-!
Splits the higher-rank Mordell-Weil lower bound (`n ≤ Module.finrank ℤ E.Point`
for analytic order `n ≥ 2`) for rational elliptic curves by integrality of the
j-invariant:
- `H1`: integral j-invariant (`E.«j».den = 1`), curves with everywhere
  potentially good reduction (including all rational CM curves);
- `H2`: non-integral j-invariant (`2 ≤ E.«j».den`), strictly non-CM curves with
  potential multiplicative reduction at every prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R2

/-- Higher-rank Mordell-Weil lower bound for rational elliptic curves with integral j-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    E.«j».den = 1 →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      n ≤ Module.finrank ℤ E.Point

/-- Higher-rank Mordell-Weil lower bound for rational elliptic curves with non-integral j-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    2 ≤ E.«j».den →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      n ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H4 := by
  intro h1 h2 E _ N _ f hmatch n hn hvan hne
  have hpos : 0 < E.«j».den := E.«j».den_pos
  by_cases hj : E.«j».den = 1
  · exact h1 E N f hj hmatch n hn hvan hne
  · exact h2 E N f (by omega) hmatch n hn hvan hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R2

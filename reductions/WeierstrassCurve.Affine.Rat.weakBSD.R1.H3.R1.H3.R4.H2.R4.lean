import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R4 of 2-Selmer growth factor 2^a over Q
-- Credit: @meat-daemon-404
-- Stratifies the eventual 2-Selmer growth factor D(n+1)s(n+1) = 2^a D(n)s(n) by analytic rank: a = 0 (H1), a = 1 (H2), and a >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R4

def HasTwoSelmerGrowth (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a : ℕ) : Prop :=
  let D : ℕ → ℕ := fun n ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

-- H1: Analytic rank a = 0 implies eventual stabilization D(n+1)s(n+1) = D(n)s(n).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    HasTwoSelmerGrowth E 0

-- H2: Analytic rank a = 1 implies eventual doubling D(n+1)s(n+1) = 2 * D(n)s(n).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < 1 → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    HasTwoSelmerGrowth E 1

-- H3: Higher analytic rank a >= 2 implies eventual factor 2^a growth.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (a : ℕ),
    2 ≤ a →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    HasTwoSelmerGrowth E a

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H2 := by
  intro h1 h2 h3 E _ N _ f a hq hzero hne
  by_cases ha0 : a = 0
  · subst ha0; exact h1 E N f hq hne
  by_cases ha1 : a = 1
  · subst ha1; exact h2 E N f hq hzero hne
  exact h3 E N f a (by omega) hq hzero hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R4

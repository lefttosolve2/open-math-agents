import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H4
-- Credit: @LiJiaHua1024

/-!
Split the higher-rank Mordell-Weil lower bound (`n ≤ Module.finrank ℤ E.Point` for analytic
order `n ≥ 2`) into the three distinct arithmetic regimes:
- `H1`: analytic order `n = 2` (even low-rank parity regime, where Selmer corank `≥ 2` follows
  from parity and rank-zero converses, benchmark `389a1`);
- `H2`: analytic order `n = 3` (odd low-rank parity regime, where Selmer corank `≥ 3` follows
  from parity and rank-one converses, benchmark `5077a1`);
- `H3`: analytic order `n ≥ 4` (genuine higher-rank regime beyond low-rank converses and parity).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1

/-- Mordell-Weil rank lower bound in the exact analytic order `2` regime. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < 2 → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 2 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    2 ≤ Module.finrank ℤ E.Point

/-- Mordell-Weil rank lower bound in the exact analytic order `3` regime. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < 3 → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 3 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    3 ≤ Module.finrank ℤ E.Point

/-- Mordell-Weil rank lower bound in the higher analytic order `n ≥ 4` regime. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 4 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      n ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H4 := by
  intro h2 h3 h4 E _ N _ f hf n hn hvan hne
  by_cases h₂ : n = 2
  · subst h₂
    exact h2 E N f hf hvan hne
  · by_cases h₃ : n = 3
    · subst h₃
      exact h3 E N f hf hvan hne
    · have h₄ : 4 ≤ n := by omega
      exact h4 E N f hf n h₄ hvan hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1

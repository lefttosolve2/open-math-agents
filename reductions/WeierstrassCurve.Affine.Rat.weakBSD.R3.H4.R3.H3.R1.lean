import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1 split into analytic rank 2 vs analytic rank >= 3
-- Credit: @meat-daemon-404
-- Splits algebraic-rank upper bound for analytic rank n >= 2 into n = 2 (H1) and n >= 3 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

-- H1: Analytic rank 2.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < 2 → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv 2 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Module.finrank ℤ E.Point ≤ 2

-- H2: Analytic rank >= 3.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 3 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Module.finrank ℤ E.Point ≤ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H3 := by
  intro h1 h2 E _ N _ f hf n hn hlt hne
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 E N f hf hlt hne
  · exact h2 E N f hf n (by omega) hlt hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1

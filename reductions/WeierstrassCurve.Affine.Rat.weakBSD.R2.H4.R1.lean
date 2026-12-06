import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H4.R1 of nonzero weighted Mellin tail moment over Q
-- Credit: @meat-daemon-404
-- Stratifies the nonzero parity-compatible Mellin moment by algebraic rank: rank 0 (H1), rank 1 (H2), and higher rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H4_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2 Set

-- H1: Nonzero parity-compatible weighted Mellin moment for algebraic rank 0 curves over Q.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    (∀ t : ℝ, 0 < t → (P.f t).im = 0) →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    Module.finrank ℤ E.Point = 0 →
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ Module.finrank ℤ E.Point + 1) ∧
      (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ Module.finrank ℤ E.Point) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0

-- H2: Nonzero parity-compatible weighted Mellin moment for algebraic rank 1 curves over Q.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    (∀ t : ℝ, 0 < t → (P.f t).im = 0) →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    Module.finrank ℤ E.Point = 1 →
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ Module.finrank ℤ E.Point + 1) ∧
      (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ Module.finrank ℤ E.Point) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0

-- H3: Nonzero parity-compatible weighted Mellin moment for algebraic rank >= 2 curves over Q.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    (∀ t : ℝ, 0 < t → (P.f t).im = 0) →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ Module.finrank ℤ E.Point + 1) ∧
      (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ Module.finrank ℤ E.Point) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H4 := by
  intro h1 h2 h3 E _ N L P hN hL hP hk hSelf hComplete hReal hε
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · exact h1 E N L P hN hL hP hk hSelf hComplete hReal hε hr0
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · exact h2 E N L P hN hL hP hk hSelf hComplete hReal hε hr1
  exact h3 E N L P hN hL hP hk hSelf hComplete hReal hε (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H4_R1

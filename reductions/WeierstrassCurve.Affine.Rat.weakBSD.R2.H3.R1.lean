import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1 of Mellin tail orthogonality over Q
-- Credit: @meat-daemon-404
-- Separates vanishing of the 0th Mellin moment (central value, H1), 1st moment (first derivative, H2), and higher moments n >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2 Set

-- H1: Vanishing of the 0th Mellin tail moment when algebraic rank is positive and even.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    0 < Module.finrank ℤ E.Point →
    (1 : ℂ) = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    (∫ t in Ioi (1 : ℝ), P.f t) = 0

-- H2: Vanishing of the 1st logarithmic Mellin tail moment when algebraic rank >= 2 and odd.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    1 < Module.finrank ℤ E.Point →
    (-1 : ℂ) = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    (∫ t in Ioi (1 : ℝ), Real.log t • P.f t) = 0

-- H3: Vanishing of higher parity-compatible logarithmic Mellin tail moments (2 <= n < rank).
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    ∀ n, 2 ≤ n → n < Module.finrank ℤ E.Point →
      (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
      (∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t) = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H3 := by
  intro h1 h2 h3 E _ N L P hN hL hP hk hSelf hComplete hε n hn hpar
  rcases n with _ | _ | n
  · simp only [pow_zero, one_smul] at hpar ⊢
    exact h1 E N L P hN hL hP hk hSelf hComplete hε hn hpar
  · simp only [Nat.zero_add, pow_one] at hpar ⊢
    exact h2 E N L P hN hL hP hk hSelf hComplete hε hn hpar
  · exact h3 E N L P hN hL hP hk hSelf hComplete hε (n + 2) (by omega) hn hpar

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1

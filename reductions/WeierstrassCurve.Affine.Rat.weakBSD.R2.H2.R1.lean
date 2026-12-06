import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H2.R1 of arithmetic root-number parity over Q
-- Credit: @meat-daemon-404
-- Splits root-number parity P.epsilon = (-1)^rank(E(Q)) into even algebraic rank (root number +1, H1) and odd algebraic rank (root number -1, H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H2_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- H1: Even algebraic rank implies root number +1 for the completed L-function pair.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    Even (Module.finrank ℤ E.Point) →
    P.ε = 1

-- H2: Odd algebraic rank implies root number -1 for the completed L-function pair.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    Odd (Module.finrank ℤ E.Point) →
    P.ε = -1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H2 := by
  intro h1 h2 E _ N L P hN hL hP hk hSelf hComplete
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · rw [h1 E N L P hN hL hP hk hSelf hComplete hev, hev.neg_one_pow]
  · rw [h2 E N L P hN hL hP hk hSelf hComplete hodd, hodd.neg_one_pow]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H2_R1

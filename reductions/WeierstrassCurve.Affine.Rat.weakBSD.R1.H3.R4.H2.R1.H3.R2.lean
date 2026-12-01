import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R2 of step WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3
-- Credit: @LiJiaHua1024

/-! Split the dyadic descent convergence bound from a nonzero k-th Taylor
derivative of the Hasse-Weil L-function at s = 1 into three analytic-rank
regimes:
H1: k = 0 (nonvanishing central value L(1) ≠ 0, where Kolyvagin's Euler
    system bounds the 2-primary Selmer growth at scale 2^1);
H2: k = 1 (nonvanishing first derivative L'(1) ≠ 0, where Gross-Zagier and
    Kolyvagin bound the 2-primary Selmer growth at scale 2^2);
H3: 2 ≤ k (higher-order nonvanishing Taylor derivative, where the dyadic
    descent series converges at scale 2^(k+1)). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R2

/-- Dyadic descent convergence at scale 2^1 when the central value L(1) is nonzero (k = 0). -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, k = 0 → iteratedDeriv k L 1 ≠ 0 →
    Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^(k+1))^n)

/-- Dyadic descent convergence at scale 2^2 when the first derivative L'(1) is nonzero (k = 1). -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, k = 1 → iteratedDeriv k L 1 ≠ 0 →
    Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^(k+1))^n)

/-- Dyadic descent convergence at scale 2^(k+1) for higher-order nonzero derivatives (2 ≤ k). -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, 2 ≤ k → iteratedDeriv k L 1 ≠ 0 →
    Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^(k+1))^n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H3 := by
  intro h0 h1 h2 E _ L hL X k hk
  by_cases hk0 : k = 0
  · exact h0 E L hL k hk0 hk
  · by_cases hk1 : k = 1
    · exact h1 E L hL k hk1 hk
    · exact h2 E L hL k (by omega) hk

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R2

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the divergence of the dyadic descent series `∑ X(n) / (2 ^ k) ^ n` under a vanishing Taylor
jet of order `k` at `s = 1` into three disjoint analytic-rank regimes:
- `H1`: `k = 0`, the unconditional baseline divergence of `∑ X(n)`;
- `H2`: `k = 1`, the analytic rank `≥ 1` regime (`iteratedDeriv 0 L 1 = 0`), where divergence of
  `∑ X(n) / 2 ^ n` reflects positive `2 ^ ∞`-Selmer corank;
- `H3`: `2 ≤ k`, the higher-rank regime where all derivatives of `L` at `s = 1` of order `< k`
  vanish.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R2

/-- Baseline divergence of the unweighted dyadic descent series (`k = 0`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    let X := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ) ^ 0) ^ n)

/-- Analytic rank `≥ 1` regime (`k = 1`): vanishing of `L` at `s = 1` prevents convergence of
the weight-`2 ^ (-n)` dyadic descent series. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    let X := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    iteratedDeriv 0 L 1 = 0 →
      ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ) ^ 1) ^ n)

/-- Higher-rank regime (`2 ≤ k`): vanishing of the Taylor jet of order `k` at `s = 1` prevents
convergence of the dyadic descent series at scale `2 ^ k`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    let X := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ k : ℕ, 2 ≤ k → (∀ j < k, iteratedDeriv j L 1 = 0) →
      ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ) ^ k) ^ n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H2 := by
  intro h0 h1 hhigh E _ L hL X k hk
  by_cases hk0 : k = 0
  · subst hk0
    exact h0 E L hL
  · by_cases hk1 : k = 1
    · subst hk1
      exact h1 E L hL (hk 0 (by omega))
    · exact hhigh E L hL k (by omega) hk

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R2

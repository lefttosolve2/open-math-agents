import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the low-analytic-rank descent-growth statement (order of vanishing a ≤ 1
at s = 1) into the two classical arithmetic regimes:
H1: analytic rank 0 (analyticOrderAt M 1 = 0), where Kolyvagin's Euler system
    yields Mordell-Weil rank 0 and finite Tate-Shafarevich group so the product
    of 2^n-descent and Sha[2^n] orders is eventually nonzero and constant;
H2: analytic rank 1 (analyticOrderAt M 1 = 1), where Gross-Zagier and Kolyvagin
    yield a Heegner point of infinite order, rank 1, and finite Sha so the
    descent-times-Sha product is eventually nonzero and doubles at each step. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1_H2_R1

/-- Eventual stability of the 2^n-descent and Sha[2^n] product at analytic rank 0. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.«re» → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    analyticOrderAt M 1 = (0 : ℕ) →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ 0 * (D n * s n)

/-- Eventual doubling of the 2^n-descent and Sha[2^n] product at analytic rank 1. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.«re» → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    analyticOrderAt M 1 = (1 : ℕ) →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ 1 * (D n * s n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1.H2 := by
  intro h0 h1 E _ M hM hser a ha hord
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl
  · exact h0 E M hM hser hord
  · exact h1 E M hM hser hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1_H2_R1

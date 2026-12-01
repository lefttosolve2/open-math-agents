import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1.H3
-- Credit: @LiJiaHua1024

/-! Split the higher-rank (`2 ≤ a`) 2-descent growth law for an entire
continuation `M` of the L-series of `E` over `ℚ` into three regimes by the
order of vanishing `a` at `s = 1` and its parity (root number sign):
H1: analytic rank `a = 2` (the minimal higher-rank even case);
H2: even analytic rank `3 ≤ a` (`Even a`, global root number `+1`);
H3: odd analytic rank `3 ≤ a` (`Odd a`, global root number `-1`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1_H3_R1

/-- Higher-rank 2-descent growth law when the order of vanishing at `1` is `a = 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.«re» → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ a : ℕ, a = 2 → analyticOrderAt M 1 = a →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- Higher-rank 2-descent growth law for even orders of vanishing `3 ≤ a`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.«re» → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ a : ℕ, 3 ≤ a → Even a → analyticOrderAt M 1 = a →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- Higher-rank 2-descent growth law for odd orders of vanishing `3 ≤ a`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : ℂ → ℂ), Differentiable ℂ M →
    (∀ s : ℂ, 2 < s.«re» → M s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ a : ℕ, 3 ≤ a → Odd a → analyticOrderAt M 1 = a →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ K, ∀ n, K ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 E _ M hM hser a ha hord
  by_cases ha2 : a = 2
  · exact h1 E M hM hser a ha2 hord
  · rcases Nat.even_or_odd a with heven | hodd
    · exact h2 E M hM hser a (by omega) heven hord
    · exact h3 E M hM hser a (by omega) hodd hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1_H3_R1

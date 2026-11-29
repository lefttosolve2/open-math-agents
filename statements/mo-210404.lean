import Mathlib

/-!
# Krasnoselskii iteration driven by a converging parameter

Source: https://mathoverflow.net/questions/210404
Problem by user 61389 (MathOverflow; CC BY-SA 3.0).

Let `X, Y` be compact convex subsets of a Euclidean space, `T₁ : Y → Y` nonexpansive,
`T₂ : X × Y → X` nonexpansive in `x` for each fixed `y` and Lipschitz in `y` uniformly in `x`.
For `λ, ρ ∈ (0, 1)` consider `yₙ₊₁ = (1 - λ) yₙ + λ T₁(yₙ)` and
`xₙ₊₁ = (1 - ρ) xₙ + ρ T₂(xₙ, yₙ)`. Does `xₙ` converge to a fixed point `x̄ = T₂(x̄, ȳ)`,
where `ȳ` is the limit of `yₙ`? The statement below asserts that the answer is negative.
-/

namespace OMA.S_mo_210404

open Filter Topology

/-- The coupled iteration need not converge. -/
theorem main : ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X Y : Set E), IsCompact X → Convex ℝ X → IsCompact Y → Convex ℝ Y →
    ∀ (T₁ : E → E) (T₂ : E → E → E),
      Set.MapsTo T₁ Y Y → LipschitzOnWith 1 T₁ Y →
      (∀ x ∈ X, ∀ y ∈ Y, T₂ x y ∈ X) →
      (∀ y ∈ Y, LipschitzOnWith 1 (fun x => T₂ x y) X) →
      (∃ L : NNReal, ∀ x ∈ X, LipschitzOnWith L (T₂ x) Y) →
      ∀ (lam rho : ℝ), 0 < lam → lam < 1 → 0 < rho → rho < 1 →
      ∀ (x y : ℕ → E), x 0 ∈ X → y 0 ∈ Y →
        (∀ n, y (n + 1) = (1 - lam) • y n + lam • T₁ (y n)) →
        (∀ n, x (n + 1) = (1 - rho) • x n + rho • T₂ (x n) (y n)) →
        ∃ xbar ybar : E, Tendsto y atTop (𝓝 ybar) ∧ T₁ ybar = ybar ∧
          Tendsto x atTop (𝓝 xbar) ∧ T₂ xbar ybar = xbar := by
  sorry

end OMA.S_mo_210404

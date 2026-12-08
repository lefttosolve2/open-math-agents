import Mathlib

/-!
# A nonlinear integral equation for a distribution function
Source: https://mathoverflow.net/questions/264797

The asker wants to solve `F(x) = exp(-η (1 - ∫_0^x F(x-y) g(y) dy))` for a distribution
function `F` on `[0,∞)`, where `g` is a probability density on `[0,∞)`, and reports that an
ad hoc numerical approximation is not monotone and exceeds 1.

Claim (for every `η > 0` and every probability density `g` supported on `[0,∞)`):
the equation has a solution `F` that is nondecreasing with values in `(0,1]`; it is the
pointwise limit of the (monotonically increasing) Picard iterates started from `F = 0`; and it
is the only bounded measurable solution on `[0,∞)`.
-/

namespace OMA.S_mo_264797

open MeasureTheory Set Filter Topology

/-- One application of the right hand side of the equation. -/
noncomputable def step (η : ℝ) (g F : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-η * (1 - ∫ y in Ioc (0 : ℝ) x, F (x - y) * g y))

theorem main : ∀ (η : ℝ), 0 < η → ∀ (g : ℝ → ℝ), (∀ y, 0 ≤ g y) → (∀ y, y < 0 → g y = 0) →
    Integrable g → ∫ y, g y = 1 →
    ∃ F : ℝ → ℝ, MonotoneOn F (Ici 0) ∧ (∀ x, 0 ≤ x → 0 < F x ∧ F x ≤ 1) ∧
      (∀ x, 0 ≤ x → F x = step η g F x) ∧
      (∀ x, 0 ≤ x → Tendsto (fun k : ℕ => (step η g)^[k] (fun _ => (0 : ℝ)) x) atTop (𝓝 (F x))) ∧
      (∀ G : ℝ → ℝ, Measurable G → (∃ C : ℝ, ∀ x, 0 ≤ x → |G x| ≤ C) →
        (∀ x, 0 ≤ x → G x = step η g G x) → ∀ x, 0 ≤ x → G x = F x) := by
  sorry

end OMA.S_mo_264797

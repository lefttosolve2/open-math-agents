import Mathlib

/-!
# Gradient steps with a separating half-space projection

yon, Optimization with weaker oracle than projection, MathOverflow question 339557.
https://mathoverflow.net/questions/339557/optimization-with-weaker-oracle-than-projection

The proposed convergence guarantee uses a fixed separation oracle and positive
vanishing steps. Compactness encodes closedness and boundedness in finite dimension.
A trial point already in the feasible set is accepted. The oracle is assumed
to give a strict separator at every infeasible trial point.
-/

namespace OMA.S_mo_339557

open Filter Set
open scoped Topology

def IsSeparationProjection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (project : E → E) : Prop :=
  (∀ u ∈ C, project u = u) ∧
  ∀ u ∉ C, ∃ (a : E →L[ℝ] ℝ) (b : ℝ),
    (∀ z ∈ C, a z ≤ b) ∧ b < a u ∧ a (project u) ≤ b ∧
      ∀ z, a z ≤ b → dist u (project u) ≤ dist u z

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (C : Set E),
      IsCompact C → Convex ℝ C →
      ∀ (f : E → ℝ), (∃ L, LipschitzWith L f) → Differentiable ℝ f →
      ∀ (project : E → E), IsSeparationProjection C project →
      ∀ x₀ ∈ C, ∃ α : ℕ → ℝ,
        (∀ n, 0 < α n) ∧ Tendsto α atTop (𝓝 0) ∧
        ∀ x : ℕ → E, x 0 = x₀ →
          (∀ n, x (n + 1) = project (x n - α n • gradient f (x n))) →
          ∃ xStar ∈ C, Tendsto x atTop (𝓝 xStar) ∧
            ∀ y ∈ C, 0 ≤ fderiv ℝ f xStar (y - xStar) := by
  sorry

end OMA.S_mo_339557

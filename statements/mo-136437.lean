import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tangential boundary regularity for optimal transport maps
Source: https://mathoverflow.net/questions/136437
Use the global Alexandrov interpretation of the displayed equation on Euclidean
space. The question is whether global Lipschitz control suffices without a
separate convex-gradient-image assumption. The boundary point is the origin,
the inward unit direction is e, and its orthogonal complement is the tangent
hyperplane. The conclusion is a pointwise tangential first-order expansion.
-/
namespace OMA.S_mo_136437
open Set Metric MeasureTheory
open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def subgradientImage {n : ℕ} (u : Space n → ℝ) (s : Set (Space n)) : Set (Space n) :=
  {p | ∃ x ∈ s, ∀ y, u x + inner ℝ p (y - x) ≤ u y}

def globalAlexandrov {n : ℕ} (u : Space n → ℝ) (Ω : Set (Space n)) : Prop :=
  ∀ s : Set (Space n), MeasurableSet s →
    volume (subgradientImage u s) = volume (s ∩ Ω)

theorem main :
    ∀ (n : ℕ) (e : Space n) (Ω : Set (Space n)) (u : Space n → ℝ),
    2 ≤ n → ‖e‖ = 1 → IsOpen Ω → Convex ℝ Ω →
    ball e 1 ⊆ Ω → Ω ⊆ {x | 0 < inner ℝ e x} →
    (∃ R : ℝ, Ω ⊆ ball 0 R) → ConvexOn ℝ univ u →
    (∃ L, LipschitzWith L u) → globalAlexandrov u Ω →
    ∀ α : ℝ, 0 < α → α < 1 → ∃ p : Space n, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ x : Space n, inner ℝ e x = 0 → ‖x‖ < r →
        |u x - u 0 - inner ℝ p x| ≤ C * ‖x‖ ^ (1 + α) := by
  sorry

end OMA.S_mo_136437

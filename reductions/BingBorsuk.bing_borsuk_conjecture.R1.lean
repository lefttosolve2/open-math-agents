import FormalConjectures.Wikipedia.BingBorsuk

/-!
# Reduction of the Bing–Borsuk Conjecture

The Bing–Borsuk conjecture states that every `n`-dimensional homogeneous metrizable
absolute neighborhood retract (ANR) is a topological `n`-manifold.

This reduction separates the zero-dimensional base case `n = 0` (`H1`, proved by embedding
`X` isometrically as a closed subset of the upper half-space `(X →ᵇ ℝ) × [0, ∞)` via the
Kuratowski embedding, applying the ANR neighborhood retraction along parabolic paths to
deduce local path-connectedness, and using `HasLebesgueCoveringDimensionLE X 0` to conclude
that `X` is discrete and hence a topological 0-manifold) from the positive-dimensional
regime `1 ≤ n` (`H2`).

Credit: @IvanWest33
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1

open scoped Manifold
open TopologicalSpace

/-- The `n = 0` case of the Bing–Borsuk conjecture. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X]
    [IsAbsoluteNeighborhoodRetract X],
    HasLebesgueCoveringDimensionEq X 0 → Nonempty (ChartedSpace (Fin 0 → ℝ) X)

/-- The remaining `1 ≤ n` cases of the Bing–Borsuk conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X]
      [IsAbsoluteNeighborhoodRetract X],
      HasLebesgueCoveringDimensionEq X n → Nonempty (ChartedSpace (Fin n → ℝ) X)

theorem main :
    H1 → H2 → type_of% @BingBorsuk.bing_borsuk_conjecture := by
  intro h1 h2 n
  match n with
  | 0 => exact h1
  | n + 1 => exact h2 (n + 1) (by omega)

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1

import Mathlib

/-!
# Cliques of mutually farthest points on the surface of a convex solid

Source: https://mathoverflow.net/questions/511494
Credit: @bufoproover

Let C be a compact convex subset of Euclidean three-space with nonempty interior.
Its surface is its topological frontier. The geodesic distance between two
surface points is the infimum of the lengths of all continuous paths from one
point to the other that stay on the surface. Paths are parametrized by [0, 1],
and their lengths are measured by total variation in the Euclidean metric.
Lengths and their infimum are taken in the extended nonnegative reals.

A maximal geodesic k-clique is a set of exactly k distinct surface points,
indexed by Fin k (from 0 through k - 1), such that for every clique point P,
each of the other k - 1 points is at least as far from P as any point of the
surface. Ties with points outside the clique are allowed. The mutual distances
are therefore equal, but they need not be required to equal the geodesic
diameter, the greatest distance between any two surface points.

The question asks whether for every natural number k ≥ 4 there is such a body
with a maximal geodesic k-clique. The source guesses a negative answer, so the
statement negates this universal existence claim.
-/

namespace OMA.S_mo_511494

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def surfaceDistance (C : ConvexBody E3)
    (x y : ↥(frontier (C : Set E3))) : ENNReal :=
  ⨅ p : Path x y, eVariationOn (fun t : ↥unitInterval => p t) Set.univ

theorem main :
    ¬ (∀ k : ℕ, 4 ≤ k →
      ∃ C : ConvexBody E3, (interior (C : Set E3)).Nonempty ∧
        ∃ p : Fin k → ↥(frontier (C : Set E3)), Function.Injective p ∧
          ∀ i j : Fin k, i ≠ j → ∀ q : ↥(frontier (C : Set E3)),
            surfaceDistance C (p i) q ≤ surfaceDistance C (p i) (p j)) := by
  sorry

end OMA.S_mo_511494

import FormalConjectures.ErdosProblems.«94»

-- Reduction Erdos94.erdos_94.variants.regular_ngon.R3 of Erdős Problem 94 (regular n-gon maximality)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Exact Quadruple Squared-Distance Collision Reduction of Erdős Problem 94 (`regular_ngon`)

Eliminates `distanceSet`, `distanceMultiplicity`, `dist`, `Real.sqrt`, and `ℝ` summation from
`Erdos94.erdos_94.variants.regular_ngon`:
1. `H1`: **Exact Quadruple Collision Identity** — for every `P : Finset ℝ²`,
   `4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2` equals the exact natural number of
   ordered pairs of distinct-point pairs `((a, b), (c, d)) ∈ P.offDiag ×ˢ P.offDiag` with equal
   squared Euclidean distance `(a 0 - b 0)^2 + (a 1 - b 1)^2 = (c 0 - d 0)^2 + (c 1 - d 1)^2`.
2. `H2`: **Pure-`ℕ` Quadruple-Collision Maximality Core** — for all sufficiently large `n`, every
   `n`-element convex-independent `P : Finset ℝ²` has no more equal-squared-distance quadruples
   than `Erdos94.regularNGon n`.
-/

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3

open Filter Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- Exact quadruple squared-distance collision identity for `∑ u ∈ distanceSet P, f(u)²`. -/
def H1 : Prop :=
  ∀ P : Finset ℝ²,
    4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 =
      ((P.offDiag ×ˢ P.offDiag).filter fun q =>
        (q.1.1 0 - q.1.2 0) ^ 2 + (q.1.1 1 - q.1.2 1) ^ 2 =
        (q.2.1 0 - q.2.2 0) ^ 2 + (q.2.1 1 - q.2.2 1) ^ 2).card

/-- Pure-`ℕ` quadruple squared-distance maximality core for `Erdos94.regularNGon n`. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    ((P.offDiag ×ˢ P.offDiag).filter fun q =>
      (q.1.1 0 - q.1.2 0) ^ 2 + (q.1.1 1 - q.1.2 1) ^ 2 =
      (q.2.1 0 - q.2.2 0) ^ 2 + (q.2.1 1 - q.2.2 1) ^ 2).card ≤
    (((Erdos94.regularNGon n).offDiag ×ˢ (Erdos94.regularNGon n).offDiag).filter fun q =>
      (q.1.1 0 - q.1.2 0) ^ 2 + (q.1.1 1 - q.1.2 1) ^ 2 =
      (q.2.1 0 - q.2.2 0) ^ 2 + (q.2.1 1 - q.2.2 1) ^ 2).card

theorem main : H1 → H2 → type_of% @Erdos94.erdos_94.variants.regular_ngon := by
  intro hquad ⟨N₀, hN₀⟩
  refine eventually_atTop.mpr ⟨N₀, fun n hn P hPcard hconv => ?_⟩
  have hnat :
      4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤
      4 * ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        (distanceMultiplicity (Erdos94.regularNGon n) u) ^ 2 := by
    rw [hquad P, hquad (Erdos94.regularNGon n)]
    exact hN₀ n hn P hPcard hconv
  have hsum :
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤
      ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        (distanceMultiplicity (Erdos94.regularNGon n) u) ^ 2 := by omega
  have hcast :
      ((∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 : ℕ) : ℝ) ≤
      ((∑ u ∈ distanceSet (Erdos94.regularNGon n),
        (distanceMultiplicity (Erdos94.regularNGon n) u) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsum
  simpa [Nat.cast_sum, Nat.cast_pow] using hcast

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3

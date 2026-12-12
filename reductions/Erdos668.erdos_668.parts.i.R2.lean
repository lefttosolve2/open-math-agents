import FormalConjectures.ErdosProblems.«668»

-- Reduction Erdos668.erdos_668.parts.i.R2 of Erdős Problem 668 (part i)

/-
# Small-Increment vs. Large-Jump Regime Decomposition of Erdős Problem 668 (part i)

Let `maxUnitDistances n` denote the maximum number of unit-distance pairs among `n` points in `ℝ²`.
Passing from `n - 1` points to `n` points splits every order `n` into two complementary growth
regimes for `maxUnitDistances`:

1. `H1` (**Small-Increment Multiplicity Regime**, `maxUnitDistances n ≤ maxUnitDistances (n - 1) + 2`):
   Whenever adding one vertex increases `maxUnitDistances` by at most `2`, single-vertex unit-rhombus
   extensions of an `(n - 1)`-point maximizer have degree at most `2` and controlled isometry orbits,
   producing `m` pairwise incongruent `n`-point unit-distance maximizers for all sufficiently large `n`.
2. `H2` (**Large-Jump Multiplicity Regime**, `maxUnitDistances (n - 1) + 2 < maxUnitDistances n`):
   For every `m`, eventually every large-jump order `n` satisfying
   `maxUnitDistances (n - 1) + 2 < maxUnitDistances n` also admits `m` pairwise incongruent
   `n`-point unit-distance maximizers in `ℝ²`.
-/

namespace OMA.R_Erdos668_erdos_668_parts_i_R2

open Filter Erdos90
open scoped EuclideanGeometry

/-- Small-increment multiplicity theorem: for every `m`, eventually every `n` satisfying
`maxUnitDistances n ≤ maxUnitDistances (n - 1) + 2` admits `m` pairwise incongruent `n`-point
unit-distance maximizers in `ℝ²`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    maxUnitDistances n ≤ maxUnitDistances (n - 1) + 2 →
    ∃ A : Fin m → Finset ℝ²,
      (∀ i, (A i).card = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)

/-- Large-jump multiplicity core: for every `m`, eventually every `n` satisfying
`maxUnitDistances (n - 1) + 2 < maxUnitDistances n` admits `m` pairwise incongruent `n`-point
unit-distance maximizers in `ℝ²`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    maxUnitDistances (n - 1) + 2 < maxUnitDistances n →
    ∃ A : Fin m → Finset ℝ²,
      (∀ i, (A i).card = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)

theorem main : H1 → H2 → type_of% @Erdos668.erdos_668.parts.i := by
  intro h1 h2 m
  filter_upwards [h1 m, h2 m] with n hsmall hlarge
  by_cases h : maxUnitDistances n ≤ maxUnitDistances (n - 1) + 2
  · exact hsmall h
  · exact hlarge (lt_of_not_ge h)

end OMA.R_Erdos668_erdos_668_parts_i_R2

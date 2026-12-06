import FormalConjectures.ErdosProblems.«661»

-- Reduction Erdos661.erdos_661.variants.little_o_distinct_distances.R3 of Erdős Problem 661 (F = o(f))
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `sInf`-Free Squared-Distance Witness Reduction of Erdős Problem 661 (`F = o(f)`)

Eliminates `sInf`, `Erdos661.minimalCrossDistances`, `minimalDistinctDistances`, `crossDistanceSet`,
`Real.sqrt`, and `=o[atTop]` from `Erdos661.erdos_661.variants.little_o_distinct_distances`:
1. `H1`: **Squared-Distance Cross-Set Identity & `sInf`-Elimination Bridge** —
   (a) `#(Erdos661.crossDistanceSet A B)` equals the cardinality of the squared-distance image
       `((A ×ˢ B).image (fun p => (p.1 0 - p.2 0)^2 + (p.1 1 - p.2 1)^2))`.
   (b) If for every `ε > 0`, eventually every `n` admits disjoint `n`-point sets `A, B : Finset ℝ²`
       whose squared cross-distance count is `≤ ε * distinctDistances P` for every `2n`-point set
       `P : Finset ℝ²`, then `minimalCrossDistances ℝ² n = o(minimalDistinctDistances ℝ² (2 * n))`.
2. `H2`: **`sInf`-Free Witness-vs-Universal Core** — constructing such disjoint `A, B` for every
   `ε > 0` and all sufficiently large `n`.
-/

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R3

open Filter Finset EuclideanGeometry
open scoped EuclideanGeometry Asymptotics Classical

/-- Squared cross-distance identity plus `sInf`-free witness-vs-universal `=o[atTop]` bridge. -/
def H1 : Prop :=
  (∀ A B : Finset ℝ²,
    #(Erdos661.crossDistanceSet A B) =
      ((A ×ˢ B).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).card) ∧
  ((∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∃ A B : Finset ℝ², #A = n ∧ #B = n ∧ Disjoint A B ∧
        ∀ P : Finset ℝ², #P = 2 * n →
          (((A ×ˢ B).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).card : ℝ) ≤
            ε * (distinctDistances P : ℝ)) →
    (fun n => (Erdos661.minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
      (fun n => (minimalDistinctDistances ℝ² (2 * n) : ℝ)))

/-- `sInf`-free bipartite-witness vs universal-`2n`-point-set core. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∃ A B : Finset ℝ², #A = n ∧ #B = n ∧ Disjoint A B ∧
      ∀ P : Finset ℝ², #P = 2 * n →
        (((A ×ˢ B).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).card : ℝ) ≤
          ε * (distinctDistances P : ℝ)

theorem main : H1 → H2 → type_of% @Erdos661.erdos_661.variants.little_o_distinct_distances :=
  fun ⟨_, hbridge⟩ hcore => hbridge hcore

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R3

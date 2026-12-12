import OMAReductions.R_Erdos91_erdos_91_R3

-- Reduction Erdos91.erdos_91.R3.H2.R1 of step Erdos91.erdos_91.R3.H2

/-!
# Rare-Length Jump-Host Reduction for Erdős Problem 91 at Strict Distance Jumps

The parent step `OMA.R_Erdos91_erdos_91_R3.H2` asks for non-uniqueness of planar minimum-distance
configurations (`¬ UniqueMinimizer n`) at all sufficiently large strict jump indices
`minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1)`.

We decompose this jump step into:
1. `H1` (**Combinatorial-Geometric Rare-Length Jump Obstruction**): For every `n` and every `r ≥ 3`,
   at a strict jump `minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1)`, if there
   exists an `(n + r)`-point planar host `B ⊆ ℝ²` determining `minimalDistinctDistances ℝ² n + 1`
   distinct distances with at least one distance `d ∈ distanceSet B` of multiplicity at most `r`
   (`distanceMultiplicity B d ≤ r`), then `¬ UniqueMinimizer n`.
2. `H2` (**Asymptotic Rare-Length Host Existence at Strict Jumps**): For all sufficiently large `n`
   with `minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1)`, such an `(n + r)`-point
   host `B ⊆ ℝ²` with `r ≥ 3` and one distance of multiplicity at most `r` exists.
-/

namespace OMA.R_Erdos91_erdos_91_R3_H2_R1

open Finset EuclideanGeometry Filter Erdos91

/-- For every `n` and `r ≥ 3`, at any strict jump of `minimalDistinctDistances ℝ²`, an `(n + r)`-point
host `B ⊆ ℝ²` with `minimalDistinctDistances ℝ² n + 1` distinct distances and a distance
`d ∈ distanceSet B` occurring on at most `r` unordered pairs forces `¬ UniqueMinimizer n`. -/
def H1 : Prop :=
  ∀ n r : ℕ, 3 ≤ r →
    minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1) →
    (∃ B : Finset ℝ², B.card = n + r ∧
      distinctDistances B = minimalDistinctDistances ℝ² n + 1 ∧
      ∃ d ∈ distanceSet B, distanceMultiplicity B d ≤ r) →
    ¬ UniqueMinimizer n

/-- Eventually at every strict jump `minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1)`,
there exists `r ≥ 3` and an `(n + r)`-point planar host `B ⊆ ℝ²` realizing
`minimalDistinctDistances ℝ² n + 1` distinct distances with some `d ∈ distanceSet B` of
multiplicity at most `r`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1) →
    ∃ r : ℕ, 3 ≤ r ∧ ∃ B : Finset ℝ², B.card = n + r ∧
      distinctDistances B = minimalDistinctDistances ℝ² n + 1 ∧
      ∃ d ∈ distanceSet B, distanceMultiplicity B d ≤ r

theorem main : H1 → H2 → OMA.R_Erdos91_erdos_91_R3.H2 := by
  intro h1 h2
  filter_upwards [h2] with n hhost hjump
  obtain ⟨r, hr, B, hB⟩ := hhost hjump
  exact h1 n r hr hjump ⟨B, hB⟩

end OMA.R_Erdos91_erdos_91_R3_H2_R1

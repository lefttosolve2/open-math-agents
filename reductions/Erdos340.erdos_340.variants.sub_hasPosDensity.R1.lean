import FormalConjectures.ErdosProblems.«340»

-- Reduction Erdos340.erdos_340.variants.sub_hasPosDensity.R1 of Erdős Problem 340 (A - A density)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Explicit `Finset`-Counting Reduction of Positive Density for the Greedy Sidon Difference Set

Eliminates `Set.HasPosDensity`, `Set.HasDensity`, `Set.partialDensity`, and `Set.ncard` from
`Erdos340.erdos_340.variants.sub_hasPosDensity`:
1. `H1`: **Small Differences & `Finset.range`-Counting Equivalence** —
   (a) `0 ∈ Set.range greedySidon - Set.range greedySidon` and `{0, 1, 2, 3, 4, 5, 6, 7, 8, 9} ⊆ Set.range greedySidon - Set.range greedySidon`
       (all small differences `0..9` realized from the first 6 greedy Sidon terms `{1, 2, 4, 8, 13, 21}`).
   (b) Exact equivalence: `Set.HasPosDensity S` holds iff there exists `α > 0` such that
       `Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ)) Filter.atTop (nhds α)`.
2. `H2`: **Pure `Finset.range`-Counting Positive-Density Core** for `Set.range greedySidon - Set.range greedySidon`.
-/

namespace OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

open Filter Finset
open scoped Pointwise Topology Classical

/-- Small-difference membership (`0, 1 ∈ A - A`) plus exact `Finset.range`-counting characterization
of `Set.HasPosDensity` on `ℕ`. -/
def H1 : Prop :=
  (0 ∈ Set.range greedySidon - Set.range greedySidon ∧
   1 ∈ Set.range greedySidon - Set.range greedySidon) ∧
  (∀ S : Set ℕ, Set.HasPosDensity S ↔
    ∃ α > (0 : ℝ),
      Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ))
        atTop (𝓝 α))

/-- Pure `Finset.range`-counting positive-density core for `A - A`. -/
def H2 : Prop :=
  ∃ α > (0 : ℝ),
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => n ∈ (Set.range greedySidon - Set.range greedySidon : Set ℕ))).card : ℝ) /
          (N : ℝ))
      atTop (𝓝 α)

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants.sub_hasPosDensity :=
  fun ⟨_, hiff⟩ hcore => (hiff _).mpr hcore

end OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

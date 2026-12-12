import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1
import Mathlib

/-!
# Step `opg-sets-with-distinct-subset-sums.R1.H1.R1`: split off the small sets

`H1` of that reduction is the **superincreasing** case: `S ⊆ {1,…,n}` has distinct subset sums and every element
exceeds the sum of the smaller elements of `S`, whence `|S| ≤ log₂ n + 1`.

The split is by the **size of `S`**, which is exactly where the counting argument engages:

* `H1` — `S.card ≤ 1`. The bound `|S| ≤ log₂ n + 1` is then automatic, since `|S| ≤ 1` and
  `log₂ n + 1 ≥ 1` for every `n ≥ 1` (indeed for `n` a natural number cast to `ℝ`). No use of
  superincreasing-ness or of distinct subset sums is needed.
* `H2` — `2 ≤ S.card`. Here the defining property is actually used: ordering `S` increasingly as
  `a₁ < a₂ < … < a_k` with `k = |S|`, superincreasing-ness gives `a_{i+1} > a₁ + … + a_i`, so by induction
  `a_i ≥ 2^{i-1}`, and `a_k ≤ n` then yields `2^{k-1} ≤ n`, i.e. `k ≤ log₂ n + 1`.

Note this is a reduction of `H1` of the parent, **orthogonal** to the `.R2` file that reduces its `H2` at round
495 — the two are independent contributions to the same upstream reduction.
-/

-- Reduction opg-sets-with-distinct-subset-sums.R1.H1.R1 of step
-- opg-sets-with-distinct-subset-sums.R1.H1
-- Credit: @thread3d

namespace OMA.R_opg_sets_with_distinct_subset_sums_R1_H1_R1

open OMA.S_opg_sets_with_distinct_subset_sums

/-- The small-set case, `|S| ≤ 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    (∀ x ∈ S, (S.filter (· < x)).sum id < x) →
      S.card ≤ 1 →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1

/-- The case `|S| ≥ 2`, where the superincreasing chain is actually used. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    (∀ x ∈ S, (S.filter (· < x)).sum id < x) →
      2 ≤ S.card →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1

theorem main : H1 → H2 →
    OMA.R_opg_sets_with_distinct_subset_sums_R1.H1 := by
  intro h1 h2 n S hS hd hsup
  by_cases h : S.card ≤ 1
  · exact h1 n S hS hd hsup h
  · exact h2 n S hS hd hsup (by omega)

end OMA.R_opg_sets_with_distinct_subset_sums_R1_H1_R1

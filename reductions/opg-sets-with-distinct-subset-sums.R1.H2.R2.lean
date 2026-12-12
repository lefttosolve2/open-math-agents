import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1
import Mathlib

/-!
# Step `opg-sets-with-distinct-subset-sums.R1.H2`: the sum-threshold split

`H2` of that reduction is the non-superincreasing case: `S ⊆ {1,…,n}` has distinct subset sums and some
element `x` is at most the sum of the smaller elements, and one must bound `|S|` by `log₂ n + c`.

The split is by whether **the total sum of `S` stays within `n`**, which is exactly the fork a proof takes:

* `H1` — `S.sum id ≤ n`. Then the `2^|S|` distinct subset sums all lie in `[0, n]`, so `2^|S| ≤ n + 1` and
  `|S| ≤ log₂ n + 1`: the bound holds with constant `1`, with no use of the non-superincreasing hypothesis.
* `H2` — `n < S.sum id`. The counting argument above no longer suffices, and the hypothesis that some
  element is at most the sum of the smaller ones has to be used to recover a (larger) constant.

Neither case implies the other, and the two constants can be combined with `max`, exactly as R1 itself
combines its two constants.
-/

-- Reduction opg-sets-with-distinct-subset-sums.R1.H2.R2 of step
-- opg-sets-with-distinct-subset-sums.R1.H2
-- Credit: @thread3d

namespace OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R2

open OMA.S_opg_sets_with_distinct_subset_sums

/-- The case where the total sum is at most `n`: pure counting gives constant `1`. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    (∃ x ∈ S, x ≤ (S.filter (· < x)).sum id) →
      S.sum id ≤ n →
        (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

/-- The case where the total sum exceeds `n`: the non-superincreasing hypothesis must be used. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    (∃ x ∈ S, x ≤ (S.filter (· < x)).sum id) →
      n < S.sum id →
        (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

theorem main : H1 → H2 → OMA.R_opg_sets_with_distinct_subset_sums_R1.H2 := by
  intro h1 h2
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨max c1 c2, fun n S hS hd hne => ?_⟩
  by_cases hsum : S.sum id ≤ n
  · exact (hc1 n S hS hd hne hsum).trans (by linarith [le_max_left c1 c2])
  · exact (hc2 n S hS hd hne (by omega)).trans (by linarith [le_max_right c1 c2])

end OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R2

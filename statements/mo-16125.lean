import Mathlib

/-!
# Closed form Information measure on a dataset

Source: https://mathoverflow.net/questions/16125

A histogram gives a data-only information measure. For any bin width,
the Shannon entropy of the occupied bins has a closed form in their
counts, between zero and the logarithm of the sample size.
-/

namespace OMA.S_mo_16125

open scoped BigOperators

noncomputable def bin (w x : ℝ) : ℤ := ⌊x / w⌋

noncomputable def count (s : Finset ℝ) (w : ℝ) (k : ℤ) : ℝ :=
  (s.filter (fun x => bin w x = k)).card

theorem main : ∀ (s : Finset ℝ) (hs : s.Nonempty) (w : ℝ) (_hw : 0 < w),
    let bins := s.image (bin w)
    let n : ℝ := s.card
    let entropy := -(∑ k ∈ bins, (count s w k / n) * Real.log (count s w k / n))
    entropy = Real.log n - (∑ k ∈ bins, count s w k * Real.log (count s w k)) / n ∧
      0 ≤ entropy ∧ entropy ≤ Real.log n := by
  sorry

end OMA.S_mo_16125

import Mathlib

namespace OMA.S_mo_17484

/-- Weighted AM–GM inequality: for nonnegative weights `w` summing to `1` and nonnegative
reals `z` over a finite set `s`, `∏ i ∈ s, z i ^ w i ≤ ∑ i ∈ s, w i * z i`. -/
theorem main :
    ∀ {ι : Type} (s : Finset ι) (w z : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → (∀ i ∈ s, 0 ≤ z i) →
      ∏ i ∈ s, z i ^ w i ≤ ∑ i ∈ s, w i * z i := by
  sorry

end OMA.S_mo_17484

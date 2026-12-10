import Mathlib

namespace OMA.S_mo_346110

/-- Jensen's Inequality (finite form): for a convex function `f : E → ℝ` on a convex set `s`,
nonnegative weights `w` summing to `1`, and points `p i ∈ s`,
`f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i * f (p i)`. -/
theorem main :
    ∀ {ι E : Type} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ}
      (hf : ConvexOn ℝ s f) {t : Finset ι} {w : ι → ℝ} {p : ι → E},
      (∀ i ∈ t, 0 ≤ w i) → (∑ i ∈ t, w i = 1) → (∀ i ∈ t, p i ∈ s) →
        f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i * f (p i) := by
  sorry

end OMA.S_mo_346110

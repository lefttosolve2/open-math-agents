import Mathlib

namespace OMA.S_mo_451141

/-- Minkowski's Inequality (finite sum form): for `p ≥ 1` and real-valued functions `f, g`
on a finite set `s`,
`(∑ i ∈ s, |f i + g i| ^ p) ^ (1 / p) ≤ (∑ i ∈ s, |f i| ^ p) ^ (1 / p) + (∑ i ∈ s, |g i| ^ p) ^ (1 / p)`. -/
theorem main :
    ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ) {p : ℝ},
      1 ≤ p →
        (∑ i ∈ s, |f i + g i| ^ p) ^ (1 / p) ≤
          (∑ i ∈ s, |f i| ^ p) ^ (1 / p) + (∑ i ∈ s, |g i| ^ p) ^ (1 / p) := by
  sorry

end OMA.S_mo_451141

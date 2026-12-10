import Mathlib

namespace OMA.S_mo_418194

/-- Hölder's Inequality (finite sum form): for conjugate exponents `p, q : ℝ` and real-valued
functions `f, g` on a finite set `s`,
`∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, |f i| ^ p) ^ (1 / p) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q)`. -/
theorem main :
    ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ) {p q : ℝ},
      p.HolderConjugate q →
        ∑ i ∈ s, f i * g i ≤
          (∑ i ∈ s, |f i| ^ p) ^ (1 / p) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q) := by
  sorry

end OMA.S_mo_418194

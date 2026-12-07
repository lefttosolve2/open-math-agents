import Mathlib

/-!
# Sierksma's conjecture on the number of Tverberg partitions (Dutch cheese problem)

Source: G. Sierksma, 1979 (catalogue entry `sierksma-tverberg-partitions-conjecture`).
Credit: @sirrenderstudios

Conjecture (Sierksma): every set of `(r − 1)(d + 1) + 1` points in `ℝᵈ` has at least
`((r − 1)!)ᵈ` Tverberg partitions, i.e. unordered partitions into `r` nonempty parts whose convex
hulls have a common point. Tverberg's theorem guarantees at least one; the bound is attained.

Conventions:
* `d ≥ 1`, `r ≥ 2`, `N = (r − 1)(d + 1) + 1`. A set of `N` points is an injective
  `p : Fin N → (Fin d → ℝ)`.
* A partition into `r` labelled parts is a surjection `f : Fin N → Fin r` (part `j` is
  `f⁻¹{j}`; surjective means every part is nonempty). It is Tverberg if the convex hulls
  `convexHull ℝ (p '' f⁻¹{j})` have a common point.
* Since the parts are nonempty and hence distinct, each unordered partition corresponds to exactly
  `r!` labelled ones. So "at least `((r − 1)!)ᵈ` unordered Tverberg partitions" is stated as
  `r! * ((r − 1)!)ᵈ ≤` (number of labelled Tverberg partitions).
-/

namespace OMA.S_sierksma_tverberg_partitions_conjecture

/-- `f` is a labelled Tverberg partition of the points `p` into `r` nonempty parts. -/
def IsTverberg {N d r : ℕ} (p : Fin N → (Fin d → ℝ)) (f : Fin N → Fin r) : Prop :=
  Function.Surjective f ∧ ∃ x : Fin d → ℝ, ∀ j : Fin r, x ∈ convexHull ℝ (p '' (f ⁻¹' {j}))

/-- Sierksma's conjecture: `(r − 1)(d + 1) + 1` points in `ℝᵈ` have at least `((r − 1)!)ᵈ`
unordered Tverberg partitions into `r` parts. -/
theorem main :
    ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ p : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), Function.Injective p →
        r.factorial * (r - 1).factorial ^ d ≤ {f : Fin ((r - 1) * (d + 1) + 1) → Fin r |
          IsTverberg p f}.ncard := by
  sorry

end OMA.S_sierksma_tverberg_partitions_conjecture

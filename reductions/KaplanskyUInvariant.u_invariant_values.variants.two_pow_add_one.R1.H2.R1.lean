import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1
import Mathlib

/-!
# Step `Kaplansky…two_pow_add_one.R1.H2.R1`: split off the base index `r = 3`

`H2` of that reduction is an induction-step-shaped statement about the Fermat-type numbers `F_r = 2^r + 1`:

    ∀ r, 3 ≤ r → IsUInvariant (2^r + 1) → IsUInvariant (2^(r+1) + 1)

The hypothesis `3 ≤ r` makes `r = 3` the smallest admissible index, so the split is by `r = 3` versus `3 < r`:

* `H1` — `r = 3`: the step from `F₃ = 9` to `F₄ = 17`. This is a single concrete implication between two named
  numbers, and it is the base of the propagation — no uniformity in `r` is needed.
* `H2` — `3 < r`: the general step, where the implication must hold for arbitrary `r` — the range in which the
  structure of `IsUInvariant` and of the doubling `2^r ↦ 2^(r+1)` is actually used.

The branches are exhaustive and decidable, and crucially **both are inhabited**: `3 ≤ r` permits `r = 3` and also
`r = 4`, so neither branch is the round-506 empty case. `r = 3` is the boundary of the admissible set, the one index a
uniform-in-`r` argument need not cover. The conclusion contains no conjunction or existential, so the glue is a plain
`by_cases`.

**Addressability.** This family declares
`namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1`, so by round 619's rule `…_R1.H2`
is a valid reduction target — verified by this file checking clean.
-/

-- Reduction KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one.R1.H2.R1 of step
-- KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one.R1.H2
-- Credit: @thread3d

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1_H2_R1

open KaplanskyUInvariant

/-- The base index `r = 3`, i.e. `F₃ = 9` to `F₄ = 17`. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r = 3 → IsUInvariant (2 ^ r + 1) → IsUInvariant (2 ^ (r + 1) + 1)

/-- The general step `3 < r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≠ 3 → IsUInvariant (2 ^ r + 1) → IsUInvariant (2 ^ (r + 1) + 1)

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1.H2 := by
  intro h1 h2 r h3 hU
  by_cases h : r = 3
  · exact h1 r h3 h hU
  · exact h2 r h3 h hU

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1_H2_R1

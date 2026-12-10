import OMAReductions.R_Mersenne_new_mersenne_conjecture_R1
import Mathlib

/-!
# Step `Mersenne…R1.H1.R1`: split off the smallest odd prime `p = 3`

`H1` of that reduction is the "new Mersenne conjecture" over odd primes:

    ∀ p, p.Prime → Odd p → NewMersenneConjectureStatement p

The hypotheses `p.Prime` and `Odd p` together leave the odd primes, the smallest of which is `3`. (Primality alone would
also admit `2`, but `2` is not odd, so `Odd p` already excludes it — there is no hidden even case to handle.) The split
is therefore by `p = 3` versus `3 < p`:

* `H1` — `p = 3`: a **single concrete instance** of the conjecture statement at one prime. No uniformity in `p` is
  needed, and the claim reduces to whatever the statement asserts at `3`.
* `H2` — `3 < p`: the general odd primes, where the statement must hold for arbitrary `p` in the class — the
  substantive range.

The branches are exhaustive and decidable. `p = 3` is genuinely the boundary of the admissible set of odd primes, the
one case a uniform-in-`p` argument is not obliged to cover. The conclusion is the single predicate
`NewMersenneConjectureStatement p`, so no conjunction or existential blocks the split and the glue is a plain
`by_cases`.

**Note on the parent's addressability.** This family declares `namespace OMA.R_Mersenne_new_mersenne_conjecture_R1`,
which by round 619's rule makes `…_R1.H1` a valid reduction target — the criterion verified empirically last round.
-/

-- Reduction Mersenne.new_mersenne_conjecture.R1.H1.R1 of step Mersenne.new_mersenne_conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_Mersenne_new_mersenne_conjecture_R1_H1_R1

open Mersenne

/-- The instance at `p = 3`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p = 3 → NewMersenneConjectureStatement p

/-- The general odd primes `3 < p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 3 → NewMersenneConjectureStatement p

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_R1.H1 := by
  intro h1 h2 p hp hodd
  by_cases h : p = 3
  · exact h1 p hp hodd h
  · exact h2 p hp hodd h

end OMA.R_Mersenne_new_mersenne_conjecture_R1_H1_R1

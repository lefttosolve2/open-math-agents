import OMAReductions.R_oeis_a000978_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a000978.R1.H2.R1.H1.R1`: split off the boundary prime `p = 5`

`H1` of that reduction is a primality criterion:

    ∀ p : ℕ, p.Prime → 3 < p → S (W p) (p - 1) = S (W p) 0 → (W p).Prime

The hypothesis `3 < p` makes `5` the smallest admissible prime, so the split is by `p = 5` versus `5 < p`:

* `H1` — `p = 5`: the witness `W 5` and the equality `S (W 5) 4 = S (W 5) 0` are concrete, so this is a **single
  finite check** — evaluate the two `S` values and the primality of the one number `W 5`.
* `H2` — `5 < p`: the general case, where `W p` grows with `p` and the equality hypothesis must be exploited to
  conclude primality. This is where the criterion's mechanism lives.

The branches are exhaustive and decidable, and `p = 5` is genuinely the boundary of the admissible set: the case a
uniform-in-`p` argument does not have to cover. The conclusion `(W p).Prime` is a single predicate with no
existential constant, so `main` is a plain case split with no constant-combination obligation.
`main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a000978.R1.H2.R1.H1.R1 of step oeis-a000978.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a000978_R1_H2_R1_H1_R1

open OMA.S_oeis_a000978

/-- The boundary prime `p = 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p = 5 →
    S (W p) (p - 1) = S (W p) 0 → (W p).Prime

/-- The admissible primes strictly above `5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≠ 5 →
    S (W p) (p - 1) = S (W p) 0 → (W p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1.H1 := by
  intro h1 h2 p hp h3
  by_cases h : p = 5
  · exact h1 p hp h3 h
  · exact h2 p hp h3 h

end OMA.R_oeis_a000978_R1_H2_R1_H1_R1

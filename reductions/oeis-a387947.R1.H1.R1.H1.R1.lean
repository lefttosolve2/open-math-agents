import OMAReductions.R_oeis_a387947_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a387947.R1.H1.R1.H1.R1`: split off the boundary prime `p = 7`

`H1` of that reduction asserts, for every prime `p ≥ 7`, the existence of primes `s < r ≤ p²` satisfying the modular
congruence

    (r - 1)² ≡ (s - 1)²  [MOD p²]

The hypothesis `7 ≤ p` makes `7` the smallest admissible prime, so the split is by `p = 7` versus `7 < p`:

* `H1` — `p = 7`: the constraint is `r ≤ 49` with `r, s` prime and `s < r`, and the congruence is modulo `49`. This
  is a **single finite search** over the primes below `49` — entirely concrete, needing no uniformity in `p`.
* `H2` — `7 < p`: the general case, where `r` may range up to `p²` and the existence must be argued for arbitrary
  admissible `p`. This is where the structure of the pair `(r, s)` relative to `p²` — the mechanism producing the
  congruence — is actually needed.

The branches are exhaustive and decidable, and `p = 7` is genuinely the boundary of the admissible set: the case a
uniform-in-`p` argument does not have to cover. `main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a387947.R1.H1.R1.H1.R1 of step oeis-a387947.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a387947_R1_H1_R1_H1_R1

/-- The boundary prime `p = 7`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p = 7 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ p ^ 2 ∧
      (r - 1) ^ 2 ≡ (s - 1) ^ 2 [MOD p ^ 2]

/-- The admissible primes strictly above `7`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≠ 7 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ p ^ 2 ∧
      (r - 1) ^ 2 ≡ (s - 1) ^ 2 [MOD p ^ 2]

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H1_R1.H1 := by
  intro h1 h2 p hp h7
  by_cases h : p = 7
  · exact h1 p hp h7 h
  · exact h2 p hp h7 h

end OMA.R_oeis_a387947_R1_H1_R1_H1_R1

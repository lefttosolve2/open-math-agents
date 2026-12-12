import OMAReductions.R_oeis_a387947_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a387947…H1.R1.H2.R1`: split the congruence criterion by direction

`H2` of that reduction is the modular criterion

    (r-1)² ≡ (s-1)² [MOD p²]  ↔  (r ≡ 1 [MOD p]) ∧ (s ≡ 1 [MOD p])

for primes `s < r ≤ p²` with `p > 2` prime. Splitting by **direction of the `↔`** separates two genuinely
different pieces of arithmetic:

* `H1` (⟹) — the *hard* direction: from `(r-1)² ≡ (s-1)²` mod `p²`, deduce that **both** `r` and `s` are
  `1` mod `p`. Since `p² ` divides the difference of squares but `p²` need not divide `(r-1) - (s-1)` or its
  sum, this direction needs the size constraint `r ≤ p²` (and `s < r`) to rule out the mixed case.
* `H2` (⟸) — the *easy* direction: if `r ≡ s ≡ 1` mod `p` then both `r-1` and `s-1` are divisible by `p`, so
  their squares are congruent mod `p²` immediately.

The two directions need different hypotheses (`H1` uses `r ≤ p²`, `H2` does not), so neither implies the other;
`main` is the `⟨forward, backward⟩` constructor.
-/

-- Reduction oeis-a387947.R1.H1.R1.H2.R1 of step oeis-a387947.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a387947_R1_H1_R1_H2_R1

/-- The forward direction: the congruence forces both primes to be `1` mod `p`. -/
def H1 : Prop :=
  ∀ {p r s : ℕ}, p.Prime → 2 < p → r.Prime → s.Prime → s < r → r ≤ p ^ 2 →
    (r - 1) ^ 2 ≡ (s - 1) ^ 2 [MOD p ^ 2] →
      (r ≡ 1 [MOD p]) ∧ (s ≡ 1 [MOD p])

/-- The backward direction: both being `1` mod `p` gives the congruence for free. -/
def H2 : Prop :=
  ∀ {p r s : ℕ}, p.Prime → 2 < p → r.Prime → s.Prime → s < r → r ≤ p ^ 2 →
    (r ≡ 1 [MOD p]) ∧ (s ≡ 1 [MOD p]) →
      (r - 1) ^ 2 ≡ (s - 1) ^ 2 [MOD p ^ 2]

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H1_R1.H2 := by
  intro h1 h2 p r s hp hp2 hr hs hsr hrp
  exact ⟨fun hc => h1 hp hp2 hr hs hsr hrp hc, fun hc => h2 hp hp2 hr hs hsr hrp hc⟩

end OMA.R_oeis_a387947_R1_H1_R1_H2_R1

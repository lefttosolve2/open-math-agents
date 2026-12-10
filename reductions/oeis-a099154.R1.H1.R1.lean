import OMAReductions.R_oeis_a099154_R1
import Mathlib

/-!
# Step `oeis-a099154.R1.H1.R1`: split off the least admissible `k = 123`

`H1` of that reduction asserts a density lower bound for twin primes in square intervals:

    ∀ k : ℕ, 122 < k → 1 ≤ twinPrimesInSquareInterval k

The hypothesis `122 < k` is a legible lower bound with no upper bound, so its least element is `123`. The split is by `k = 123` versus `k ≠ 123`.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Strictness gives `123`, not `122` — thirteenth instance of the strictness rule, and
the largest boundary this session since round 831's `1110`.

**The bound `122` is unusual.** Most recent targets used round numbers or lag-derived bounds (`10`, `12`, `14`, `30`, `200`); `122` is neither. It reads
like a computational threshold — the smallest `k` for which the interval `[k², (k+1)²]` is known to contain at least one twin prime pair — which would
make it a value derived elsewhere in the development rather than chosen for convenience.

That matters for the split's *quality* rather than its validity: if `122` is a proven threshold, then `k = 123` is the first index at which the claim is
known true, which is exactly what makes the boundary informative rather than administrative. This is a case where I cannot confirm the origin from the
statement alone — the honest position is that the boundary is legible but its provenance is not, and the split is sound either way.

**The conclusion `1 ≤ twinPrimesInSquareInterval k` is a positivity claim at the minimum possible bound.** `1 ≤ x` for a natural `x` says only that the
count is nonzero — i.e. at least one twin prime pair occurs. So the branch asserts existence, not a rate, which is the weakest form of the claim and the
most plausible.

**Round 835's collision rule**: this shape is a legible-bound peel with several valid axes available (`k = 123`, an interior cut, or a split on the count),
so it sits in the low-collision class. No contention expected.

Both branches are nonempty (`k = 123` and `k = 124`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a099154_R1` with `open OMA.S_oeis_a099154`, repeated below (round 621 — `twinPrimesInSquareInterval` unqualified).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of
`122 < k → 1 ≤ twinPrimesInSquareInterval k`.
-/

-- Reduction oeis-a099154.R1.H1.R1 of step oeis-a099154.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a099154_R1_H1_R1

open OMA.S_oeis_a099154

/-- The least admissible `k = 123`. -/
def H1 : Prop :=
  ∀ k : ℕ, 122 < k → k = 123 → 1 ≤ twinPrimesInSquareInterval k

/-- The remaining range `k ≠ 123`. -/
def H2 : Prop :=
  ∀ k : ℕ, 122 < k → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1.H1 := by
  intro h1 h2 k h122
  by_cases h : k = 123
  · exact h1 k h122 h
  · exact h2 k h122 h

end OMA.R_oeis_a099154_R1_H1_R1

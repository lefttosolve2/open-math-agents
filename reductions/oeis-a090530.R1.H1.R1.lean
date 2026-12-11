import OMAReductions.R_oeis_a090530_R1
import Mathlib

/-!
# Step `oeis-a090530.R1.H1.R1`: split off the least admissible `p = 2`

`H1` of that reduction asserts a prime twin sandwich divisible by each small prime:

    ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

Two hypotheses restrict `p`, and **neither is a lower bound**:

| hypothesis | kind | effect on least element |
|---|---|---|
| `p ≤ 300` | **upper** bound | none |
| `p.Prime` | **filter** | rejects `0` and `1` |

So the floor is `0` (no lower bound, round 951's row), but the filter rejects both `0` and `1`, and **`2` is prime**. Least admissible `p` is therefore **`2`**, an adjustment of
`+2` from the floor.

**A new configuration: upper-bound-only with a filter.** The earlier upper-only cases (rounds 812, 857, 862, 864) had no filter and gave least element `0`. Here the absence of a
lower bound sets the floor at `0`, and the primality filter advances past two values:

| round | lower bound | filter | least |
|---|---|---|---|
| 812 | none | none | 0 |
| 862 | none | none | 0 |
| 911 | `3 < p` | `p.Prime` | 5 |
| **988** | **none** | **`p.Prime`** | **2** |

> So the "(floor, filter)" pair determines the answer as usual — but this is the first case where the floor comes from ℕ's minimum rather than from a hypothesis, and the filter
> then does the entire work of locating the boundary.

**Round 921's check passes by absence**: the conclusion names no numeral outside the existential (round 962's class).

**Four-term witness conjunction**: `0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime` — a positivity condition, a divisibility, and two primality conditions on `k`'s neighbours.
Note the **order**: positivity, divisibility, then the two primals. A different order compiles.

**Two truncated subtractions/addition**: `k - 1` (truncated) and `k + 1` (total). The `0 < k` hypothesis keeps `k - 1` off its floor — the round-878/913 check, satisfied by the
witness's own filter rather than by a bound on the split variable.

**No `open` line** — `Prime` is dot notation, so nothing needs qualification (round 942's negative form).

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `p = 2` — parameter peel, genuine decomposition. The `p ≠ 2` branch retains `p.Prime`, so it
ranges over odd primes.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a090530_R1` with **no `open`**; nothing to repeat. Namespace convention verified by the check
(round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a090530.R1.H1.R1 of step oeis-a090530.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a090530_R1_H1_R1

/-- The least admissible `p = 2` — the floor `0` is rejected by primality, as is `1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p = 2 →
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

/-- The remaining primes `p ≠ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p ≠ 2 →
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090530_R1.H1 := by
  intro h1 h2 p h300 hp
  by_cases h : p = 2
  · exact h1 p h300 hp h
  · exact h2 p h300 hp h

end OMA.R_oeis_a090530_R1_H1_R1

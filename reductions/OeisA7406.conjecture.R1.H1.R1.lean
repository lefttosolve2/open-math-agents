import OMAReductions.R_OeisA7406_conjecture_R1
import Mathlib

/-!
# Step `OeisA7406.conjecture.R1.H1.R1`: split off the least admissible `n = 5`

`H1` of that reduction relates a GCD to another sequence at primes:

    ∀ n : ℕ, 3 < n → n.Prime → Nat.gcd n (OeisA7406.a (n - 1)) = OeisA89026.a n

Two hypotheses restrict `n`:

| hypothesis | form | role |
|---|---|---|
| `3 < n` | strict lower bound | floor at `4` |
| `n.Prime` | **filter** | keeps primes only |

**The filter advances the boundary by one**, because `4` is not prime:

| candidate | `3 < n` | `n.Prime` | admissible |
|---|---|---|---|
| 4 | ✓ | ✗ (composite) | no |
| **5** | ✓ | **✓** | **yes** |

So the least admissible `n` is **`5`**, an adjustment of `+1` from the floor. The split is by `n = 5` versus `n ≠ 5`.

**The `Prime` filter acting on the split variable itself** (not on a derived value). Compare round 911, where `p.Prime` filtered the split variable and `3 < p` set a floor of `4`,
giving least `5` — the same computation, in a different family:

| round | bound | floor | filter | least |
|---|---|---|---|---|
| 911 | `3 < p` | 4 | `p.Prime` | **5** |
| **984** | **`3 < n`** | **4** | **`n.Prime`** | **5** |

Two independent instances of "floor `4`, filtered by primality, least `5`". The pattern is now strongly established.

**`Nat.gcd n (OeisA7406.a (n - 1))`** — a two-argument `gcd`, the second being a sequence value at `n - 1`. The subtraction is truncated but unreachable: `n ≥ 5` gives
`n - 1 ≥ 4`.

**Two sequence namespaces in one statement** — `OeisA7406.a` and `OeisA89026.a` — both written fully qualified because the parent declares **no `open`**. That is unusual and worth
noting: the statement relates two different OEIS sequences, so both prefixes are load-bearing, and a name collision between them would be silent (both are called `a`).

> `OeisA7406.a` and `OeisA89026.a` differ only in the numeric prefix. Writing one where the other belongs compiles and states something about the wrong sequence.

**Round 921's check passes**: the conclusion `… = OeisA89026.a n` names no numeral.

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `n = 5` — parameter peel, genuine decomposition.

Both branches substantive. Note the `n ≠ 5` branch still carries the `n.Prime` filter, so it ranges over primes `≥ 7`.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA7406_conjecture_R1` with **no `open`** — so both sequence prefixes are used as written (round 942's negative
form). Namespace convention verified by the check (round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction OeisA7406.conjecture.R1.H1.R1 of step OeisA7406.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA7406_conjecture_R1_H1_R1

/-- The least admissible `n = 5` — `4` is rejected by the prime filter. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime → n = 5 → Nat.gcd n (OeisA7406.a (n - 1)) = OeisA89026.a n

/-- The remaining primes `n ≠ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime → n ≠ 5 → Nat.gcd n (OeisA7406.a (n - 1)) = OeisA89026.a n

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R1.H1 := by
  intro h1 h2 n h3 hp
  by_cases h : n = 5
  · exact h1 n h3 hp h
  · exact h2 n h3 hp h

end OMA.R_OeisA7406_conjecture_R1_H1_R1

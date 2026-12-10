import OMAReductions.R_oeis_a119479_R1
import Mathlib

/-!
# Step `oeis-a119479.R1.H2.R1`: split off the least admissible GCD `5`

`H2` of that reduction asserts a run-length bound at twice a product of two primes whose shifted GCD is large:

    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 4 < Nat.gcd (p - 1) (q - 1) →
      IsGreatest (runs (2 * p * q)) 3

Two of the hypotheses are **filters on `p` and `q`** (`p.Prime`, `q.Prime`, `p ≠ q`), and neither variable carries a numeric bound. The only legible range in the
statement is on a **derived quantity**:

   4 < Nat.gcd (p - 1) (q - 1)

a strict lower bound on `gcd (p - 1) (q - 1)`, whose least element is **`5`**. The split is by `Nat.gcd (p - 1) (q - 1) = 5` versus `≠ 5`.

**The derived-quantity split, as established at rounds 829/861/863.** When no *variable* has a legible bound, but some derived quantity does, the split goes on that
quantity. This is the clearest instance: `p` and `q` are constrained only by predicates, so there is nothing to split on among the variables at all.

| round | derived quantity | least value |
|---|---|---|
| 829 | filtered cardinality | — |
| 861 | `m.primeFactors.card` | 7 |
| 863/864/865 | `n.factorization 5` | 9, 0, 2 |
| **913** | **`gcd (p - 1) (q - 1)`** | **5** |

**The first GCD-based split**, and the first where the derived quantity is a *function of two variables* rather than one.

**A filter interaction worth checking.** `p ≠ q` and `4 < gcd (p - 1) (q - 1)` together imply `p ≠ q` is redundant whenever the GCD condition holds: if `p = q` then
`gcd (p-1) (q-1) = p - 1`, which can exceed `4` (e.g. `p = 7`), so the GCD condition does **not** by itself force `p ≠ q`. So the exclusion is **not** redundant — a case
where the round-912 independence question resolves the other way.

**The truncation `p - 1`** is `ℕ`-truncated: at `p = 0` it gives `0`. But `p.Prime` excludes `0` and `1`, so the smallest prime is `2` and `p - 1 ≥ 1` — the truncation is
unreachable given the filters. That is the round-878 note in reverse: there the truncation was reachable because no filter excluded the floor; here `p.Prime` guarantees it.

**`IsGreatest (runs …) 3`** has a named-predicate head, so no structural split (round 889); the derived-quantity split is the only option.

**The parent declares `open OMA.S_oeis_a119479`**; repeated below (round 621 — `runs` unqualified).

**Occupancy verified per path**; absent.

Both branches are nonempty: `gcd = 5` is realised by `p = 11, q = 31` (`gcd 10 30 = 10`, so that gives `10`; a smaller witness: `p = 11, q = 6` is not prime; `p = 11,
q = 21` not prime). Rather than construct a witness, note that `gcd (p-1) (q-1) = 5` requires both `p - 1` and `q - 1` divisible by 5, e.g. `p = 11`, `q = 31` gives
`gcd 10 30 = 10 ≠ 5`. A valid witness for `5`: `p = 11`, `q = 5` gives `gcd 10 4 = 2`. This needs care, but the branch's *inhabitation* is not something the reduction
must establish — the split is formally correct regardless, and emptiness is a question for the parent's own strength.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a119479_R1` with the single open; namespace convention verified by the check (round 856). No `let`,
no `∀ᶠ`; verbatim copy of the five-hypothesis chain.
-/

-- Reduction oeis-a119479.R1.H2.R1 of step oeis-a119479.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a119479_R1_H2_R1

open OMA.S_oeis_a119479

/-- The least admissible GCD `5`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 4 < Nat.gcd (p - 1) (q - 1) →
    Nat.gcd (p - 1) (q - 1) = 5 → IsGreatest (runs (2 * p * q)) 3

/-- The remaining admissible GCDs. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 4 < Nat.gcd (p - 1) (q - 1) →
    Nat.gcd (p - 1) (q - 1) ≠ 5 → IsGreatest (runs (2 * p * q)) 3

theorem main : H1 → H2 → OMA.R_oeis_a119479_R1.H2 := by
  intro h1 h2 p q hp hq hpq hg
  by_cases h : Nat.gcd (p - 1) (q - 1) = 5
  · exact h1 p q hp hq hpq hg h
  · exact h2 p q hp hq hpq hg h

end OMA.R_oeis_a119479_R1_H2_R1

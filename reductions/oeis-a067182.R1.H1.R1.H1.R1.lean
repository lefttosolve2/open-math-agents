import OMAReductions.R_oeis_a067182_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a067182…H1.R1.H1.R1`: split off the least admissible `r = 256`

`H1` of that reduction is the `q = 0` case of the family's digit-sum inequality:

    ∀ r : ℕ, r < 300 → 256 ≤ r → Nat.fib r % 100 < 50 →
      digitSum (Nat.fib r / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r + 92

Two hypotheses bound `r`:

* `256 ≤ r` — a **lower** bound;
* `r < 300` — an **upper** bound.

Their intersection is the finite interval `[256, 299]`, whose least element is **`256`**. The split is by `r = 256` versus `r ≠ 256`.

**This is the two-sided interval case of the admissible-set rule, and the first in a while.** Most recent targets had a single bound (rounds 812, 830, 857, 862,
864, 866); here both bounds are on the same variable and their intersection has a genuine least element.

| bound configuration | least admissible | rounds |
|---|---|---|
| lower only | the bound | 830, 863, 865 |
| upper only | `0` | 812, 857, 862, 864 |
| **both, on one variable** | **the lower bound** | **846, 858, 867** |

So the two-sided case is the only configuration where the least element is the *larger* of the two numerals, and it is the one where the admissible set is
finite — which makes both branches finite ranges.

**The `r < 300` bound is strict**, so the interval ends at `299`; the least element is unaffected (it comes from the lower bound) but the finiteness does.

**Independent-axis check (round 866's criterion):** the third hypothesis `Nat.fib r % 100 < 50` is a condition on a derived quantity, not a range on `r`, so it
does not constrain the `r = 256` branch beyond what the split already fixes. And `256 ≤ r` is not implied by any other hypothesis. So the axis is both legible
and independent.

**All three hypotheses repeated in both branches.**

Both branches are nonempty (`r = 256` and `r = 257`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a067182_R1_H1_R1` with `open OMA.S_oeis_a067182`, repeated below (round 621).
Namespace convention verified by the check (round 856's lesson). **Addressability needed no test**: round 866 established this parent is addressable via its
`H2`, and round 748's per-parent rule classifies `H1` as well. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the three-hypothesis chain and the
three-term sum.
-/

-- Reduction oeis-a067182.R1.H1.R1.H1.R1 of step oeis-a067182.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a067182_R1_H1_R1_H1_R1

open OMA.S_oeis_a067182

/-- The least admissible `r = 256` — the lower bound of the interval `[256, 299]`. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 300 → 256 ≤ r → Nat.fib r % 100 < 50 → r = 256 →
    digitSum (Nat.fib r / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r + 92

/-- The remaining range `r ≠ 256`. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 300 → 256 ≤ r → Nat.fib r % 100 < 50 → r ≠ 256 →
    digitSum (Nat.fib r / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r + 92

theorem main : H1 → H2 → OMA.R_oeis_a067182_R1_H1_R1.H1 := by
  intro h1 h2 r hr h256 hfib
  by_cases h : r = 256
  · exact h1 r hr h256 hfib h
  · exact h2 r hr h256 hfib h

end OMA.R_oeis_a067182_R1_H1_R1_H1_R1

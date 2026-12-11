import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `Erdos470…H2.R1.H2.R1.H2.R1.H1.R1`: split off the least admissible 5-adic valuation `0`

`H1` of that reduction bounds the 5-adic valuation from above:

    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 9 → n.factorization 5 ≤ 1 → n.Pseudoperfect

The only derived quantity with a *range* is `n.factorization 5 ≤ 1` — an upper-only bound — so per round 862's rule its least admissible value is **`0`**, and
the split is by `n.factorization 5 = 0` versus `≠ 0`.

**The two siblings partition the valuation at 1/2.**

| | round 864 (`H1`) | sibling `H2` |
|---|---|---|
| bound | `factorization 5 ≤ 1` | `2 ≤ factorization 5` |
| least admissible | **`0`** | `2` |

So this pair is a **complementary partition with an upper-only / lower-only split** — round 857's symmetric case. The boundaries `0` and `2` are close because the
two halves are comparable in scale, unlike rounds 857/858 and 846/860 where a large finite half pushed the boundaries far apart.

**`factorization 5 = 0` means 5 does not divide `n`** — a substantial case, not an edge case. Combined with `¬ 3 ∣ n` and `Odd n`, the branch describes `n`
coprime to `30`, which is a natural class in this development.

**`n.primeFactors.card = 9` is an equality, so it supplies no axis** (round 863's table): a singleton constraint has no least element to single out. That leaves
the valuation bound as the only choice, exactly as in round 863 — the second consecutive target where the axis was forced rather than selected.

**All six hypotheses repeated in both branches.**

Both branches are nonempty (`factorization 5 = 0` and `= 1`), so no empty branch.

**Rules checked before writing:** parent declares the long namespace with **no `open` line** (verified by grep, round 621). Namespace convention verified by the
check (round 856's lesson). **Addressability needed no test**: round 863 established a sibling parent in this family is addressable, but this is a *different*
parent (`…H2.R1.H2.R1.H2.R1` vs `…H2.R1.H1.R1`), so per round 803 it needed its own test — which it passed. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`;
verbatim copy.
-/

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step
-- Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- The least admissible 5-adic valuation `0` — `5 ∤ n`. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 9 → n.factorization 5 ≤ 1 →
    n.factorization 5 = 0 → n.Pseudoperfect

/-- The remaining admissible valuation `1`. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 9 → n.factorization 5 ≤ 1 →
    n.factorization 5 ≠ 0 → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hodd hab hdef h3 hcard h1v
  by_cases h : n.factorization 5 = 0
  · exact h1 n hn hodd hab hdef h3 hcard h1v h
  · exact h2 n hn hodd hab hdef h3 hcard h1v h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1_H1_R1

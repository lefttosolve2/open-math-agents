import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step `Erdos470…H2.R1.H1.R1.H4.R1`: split off the least admissible 5-adic valuation `9`

`H4` of that reduction is a pseudoperfectness claim under six hypotheses:

    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 8 → 9 ≤ n.factorization 5 → n.Pseudoperfect

The hypotheses carry two derived-quantity constraints:

* `n.primeFactors.card = 8` — an **equality**, so it offers no split (there is no "least admissible" among a singleton);
* **`9 ≤ n.factorization 5`** — a **lower bound**, whose least element is `9`.

So the only admissible axis is the 5-adic valuation, and the split is by `n.factorization 5 = 9` versus `≠ 9`.

**An equality hypothesis is an axis that has already been applied.** This is the first target where one hypothesis is `x = c` and another is `c' ≤ y` — and the
distinction matters: the equality constrains `x` to a single value, so splitting on it would be the round-823 failure (a conjunct/condition already assumed).
The inequality leaves a range, so its least element is available.

| hypothesis form | split available? | why |
|---|---|---|
| `x = c` | **no** | singleton — no least element to single out |
| `c ≤ y` | **yes** | range with least element `c` |
| `y ≤ c` | **yes** | range with least element `0` (round 862) |

That table now covers all three forms and is the cleanest statement of when a hypothesis supplies an axis.

**`9 ≤ n.factorization 5` splits on a `p`-adic valuation at a specific prime**, which is a narrower constraint than the cardinality splits of rounds 829/861:
`factorization 5` counts only the exponent of `5`, not the number of distinct primes.

**The bound `n < 10 ^ 21`** is an upper bound on `n` itself, so it is a range restriction on the *variable* rather than on a derived quantity — and it is not
the axis used, because the derived-quantity bound is tighter in the sense of having a computable least element (`10 ^ 21` has no successor in the admissible
sense; `n < 10^21` admits every `n` up to `10^21 - 1`).

**All six hypotheses repeated in both branches.**

Both branches are nonempty (`factorization 5 = 9` and `= 10`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos470_…_H1_R1` with **no `open` line** (verified by grep, round 621), so
`Nat.Pseudoperfect`, `Nat.Abundant`, `Nat.Deficient`, `Nat.factorization` and `Nat.primeFactors` are used at their accessible names. Namespace convention
verified by the check (round 856's lesson). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no
`Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the six-hypothesis chain.
-/

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H1.R1.H4.R1 of step
-- Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H1.R1.H4
-- Credit: @thread3d

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H1_R1_H4_R1

/-- The least admissible 5-adic valuation `9`. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 8 → 9 ≤ n.factorization 5 →
    n.factorization 5 = 9 → n.Pseudoperfect

/-- The remaining admissible valuations. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 8 → 9 ≤ n.factorization 5 →
    n.factorization 5 ≠ 9 → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 n hn hodd hab hdef h3 hcard h9
  by_cases h : n.factorization 5 = 9
  · exact h1 n hn hodd hab hdef h3 hcard h9 h
  · exact h2 n hn hodd hab hdef h3 hcard h9 h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H1_R1_H4_R1

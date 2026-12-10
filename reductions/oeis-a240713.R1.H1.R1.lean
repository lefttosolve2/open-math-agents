import OMAReductions.R_oeis_a240713_R1
import Mathlib

/-!
# Step `oeis-a240713.R1.H1.R1`: split off the least admissible `n = 11`

`H1` of that reduction asserts a Goldbach-type property with a six-or-twelve offset, for all `n` in a range except an enumerated set:

    ∀ n : ℕ, 1 ≤ n → n ∉ ({1,2,…,10,16,34,76,229} : Finset ℕ) → n ≤ 300 →
      ∃ p₁ p₂ p₃ p₄ : ℕ,
        IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
        (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

The admissible set is `[1, 300]` minus the fourteen enumerated values, so its least element is **`11`** — `1` through `10` are all excluded,
and `11` is the first survivor. The split is by `n = 11` versus `n ≠ 11`.

* `H1` — `n = 11`: the claim is the existential at `n = 11`, i.e. a concrete pair-of-representations statement for `22`.
* `H2` — `n ≠ 11`: the remaining admissible range.

**The most constrained admissible set in the lane: fourteen exclusions.** Previous computations intersected at most five conditions
(round 759) or scanned for the next prime (round 773). Here the restriction is an explicit finite subtraction of size fourteen, and the least
element is found by checking the excluded list and taking `max + 1 = 11`. That is the round-684 rule at its most extreme, and it is why this
target was selected — round 791 established that the value of an enumeration-based split scales with the enumeration's size.

**The conclusion's existential is untouched.** `∃ p₁ p₂ p₃ p₄` sits **after all hypotheses**, the round-728 harmless position — and the split
is on a hypothesis-side parameter, so each branch receives the whole existential. No witness sharing (round 509), no constant combination
(round 727–729).

**The `∃` over four variables with a conjoined body is not itself split** — that would require all four witnesses in one branch, the round-509
trap. It is left intact.

**Absurdity of the branch is avoided.** Had I split at `n = 1`, the `n ∉ S` hypothesis would be unsatisfiable — an *empty branch*, the
round-506 rejection. Splitting at `11`, both branches are inhabited (`n = 11` and `n = 12`).

**Round 761's check:** no split on a parameter whose value settles the conclusion; the conclusion is an opaque existential and `n = 11` does
not decide it.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a240713_R1` with `open OMA.S_oeis_a240713`, repeated below
(round 621 — `IsGoldbachPair` unqualified). The Finset literal carries an explicit `: Finset ℕ` ascription, reproduced. **Addressability
tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the fourteen numerals
(`1`–`10`, `16`, `34`, `76`, `229`) were reproduced in order, which is the largest single numeral list the lane has copied.
-/

-- Reduction oeis-a240713.R1.H1.R1 of step oeis-a240713.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a240713_R1_H1_R1

open OMA.S_oeis_a240713

/-- The least admissible `n = 11`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229} : Finset ℕ) → n ≤ 300 →
    n = 11 →
    ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

/-- The remaining admissible range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229} : Finset ℕ) → n ≤ 300 →
    n ≠ 11 →
    ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

theorem main : H1 → H2 → OMA.R_oeis_a240713_R1.H1 := by
  intro h1 h2 n hn1 hnot h300
  by_cases h : n = 11
  · exact h1 n hn1 hnot h300 h
  · exact h2 n hn1 hnot h300 h

end OMA.R_oeis_a240713_R1_H1_R1

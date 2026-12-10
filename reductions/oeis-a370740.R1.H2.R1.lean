import OMAReductions.R_oeis_a370740_R1
import Mathlib

/-!
# Step `oeis-a370740.R1.H2.R1`: split off the least admissible `i = 1`

`H2` of that reduction asserts monotonicity of `a` across primorial values:

    ∀ i j : ℕ, 1 ≤ i → i < j → IsPrimorial (a i) → IsPrimorial (a j) → a i < a j

The bound `1 ≤ i` puts the floor at `1`, and — unlike the parent's `H3` (the `Prime` filter, round 919, where `1` is rejected) — the filter `IsPrimorial` **admits `1`**:

    def IsPrimorial (x : ℕ) : Prop := ∃ m : ℕ, x = primorial m

with `primorial 0 = 1`. And `a 1 = 1` from `terms 0 = [1]`, so `IsPrimorial (a 1)` holds. Hence the least admissible `i` is **`1`**, and the split is by `i = 1` versus
`i ≠ 1`.

**Same parent, same bound shape, different filter, different boundary.**

| hypothesis | filter | `1` admitted? | least admissible |
|---|---|---|---|
| round 919 (`H3`) | `(a i).Prime` | **no** | **2** |
| **round 923 (`H2`)** | **`IsPrimorial (a i)`** | **yes** (`primorial 0 = 1`) | **1** |

That is the sharpest available test of the filter-advance rule: the two statements differ *only* in the predicate, and the boundary moves by exactly the number of
rejected candidates (`1` versus `0`). The rule predicts the difference, and this pair confirms it within one parent.

**The `Prime` and `IsPrimorial` filters behave oppositely at `1`** — `1` is not prime but is the zeroth primorial. That is a mathematical fact about the two predicates,
not a naming accident, and it is exactly the kind of fact that a "these are both filters" summary would lose.

**Both branches genuine**: `i = 1` satisfies `IsPrimorial (a 1)`; the remaining range includes `i = 2` (since `a 2 = 2 = primorial 1`, also primorial).

**The bound `i < j` is relative**, so `j` has no absolute floor and cannot be split on (round 917's obstruction). `i` is the only candidate axis.

**The conclusion `a i < a j`** is a relation, so no structural split (round 889).

**The parent declares `open OMA.S_oeis_a370740`**; repeated below (round 621 — `a` and `IsPrimorial` unqualified).

**Occupancy verified by hand** against my own filings: this parent's `H3` was filed at round 919, `H2` is untouched. The stale (round 915) occupied set incorrectly showed
`H3` as free, which is why the check was done by hand this round.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a370740_R1`; namespace
convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of the five-hypothesis chain.
-/

-- Reduction oeis-a370740.R1.H2.R1 of step oeis-a370740.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a370740_R1_H2_R1

open OMA.S_oeis_a370740

/-- The least admissible `i = 1` — `a 1 = 1 = primorial 0` is primorial. -/
def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → IsPrimorial (a i) → IsPrimorial (a j) → i = 1 → a i < a j

/-- The remaining range `i ≠ 1`. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → IsPrimorial (a i) → IsPrimorial (a j) → i ≠ 1 → a i < a j

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1.H2 := by
  intro h1 h2 i j h1i hij hpi hpj
  by_cases h : i = 1
  · exact h1 i j h1i hij hpi hpj h
  · exact h2 i j h1i hij hpi hpj h

end OMA.R_oeis_a370740_R1_H2_R1

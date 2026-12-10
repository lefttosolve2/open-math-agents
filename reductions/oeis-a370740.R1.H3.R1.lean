import OMAReductions.R_oeis_a370740_R1
import Mathlib

/-!
# Step `oeis-a370740.R1.H3.R1`: split off the least admissible `i = 2`

`H3` of that reduction asserts strict monotonicity of `a` across prime values:

    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j

The bound `1 ≤ i` puts the floor at `1`, but the filter `(a i).Prime` rejects it. **Checking the definition**:

    noncomputable def terms : ℕ → List ℕ
      | 0 => [1]
      | k + 1 => terms k ++ [next (terms k)]

    noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

* `a 1 = (terms 1).getD 0 0 = 1` — and **1 is not prime**, so `i = 1` is rejected.
* `a 2 = next [1] = sInf {k | 0 < k ∧ k ∉ [1] ∧ rad (k * 1) = sInf {q | IsPrimorial q ∧ q ∉ [1]}}`. The least primorial not in `[1]` is `2`, so we need `rad k = 2`,
  i.e. `k` a power of 2, least `k = 2`. So `a 2 = 2` — **prime**.

Hence the least admissible `i` is **`2`**, and the split is by `i = 2` versus `i ≠ 2`.

**Round 899's rule, applied by checking the definition rather than guessing.** Round 917 filed a split at `1` against this same shape, noted it could not verify the
filter, and was wrong — `(a 1).Prime` is false and the branch was vacuous. This round the definition was inspected first, and the rule gives `2`.

> The rule ("advance past every value the filters reject") is only executable if the filter can be evaluated. Where it cannot, the split must be flagged as unverified —
> round 917's mistake was to note the uncertainty and then not resolve it, when the definition was available.

**`next`'s use of `rad` and `IsPrimorial`** is what makes `a 2 = 2` computable here: the target primorial is `2`, and `rad k = 2` has least solution `2`.

**The bound `i < j` is relative**, so `j` has no absolute floor and cannot be split on (round 917's obstruction). `i` is the only candidate axis.

**The conclusion `a i < a j`** is a relation, so no structural split (round 889).

**The parent declares `open OMA.S_oeis_a370740`**; repeated below (round 621 — `a` unqualified).

**Occupancy verified per path**; absent from the 28,859-path set.

Both branches are nonempty: `i = 2` with `j = 4` gives `a 2 = 2 < a 4` (whatever `a 4` is, the branch is a genuine obligation rather than a vacuous one because
`(a 2).Prime` holds).

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a370740_R1` with the single
open; namespace convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of the five-hypothesis chain.
-/

-- Reduction oeis-a370740.R1.H3.R1 of step oeis-a370740.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a370740_R1_H3_R1

open OMA.S_oeis_a370740

/-- The least admissible `i = 2` — `a 1 = 1` is not prime, `a 2 = 2` is. -/
def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → i = 2 → a i < a j

/-- The remaining range `i ≠ 2`. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → i ≠ 2 → a i < a j

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1.H3 := by
  intro h1 h2 i j h1i hij hpi hpj
  by_cases h : i = 2
  · exact h1 i j h1i hij hpi hpj h
  · exact h2 i j h1i hij hpi hpj h

end OMA.R_oeis_a370740_R1_H3_R1

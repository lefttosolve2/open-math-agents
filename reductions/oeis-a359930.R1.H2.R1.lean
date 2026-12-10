import OMAReductions.R_oeis_a359930_R1
import Mathlib

/-!
# Step `oeis-a359930.R1.H2.R1`: split off the boundary index `n = 3`

`H2` of that reduction is the Firoozbakht-type inequality for the sequence `P`:

    ∀ n : ℕ, 3 ≤ n → P (n + 1) ^ n < P n ^ (n + 1)

The hypothesis `3 ≤ n` makes `n = 3` the smallest admissible index, so the split is by `n = 3` versus `3 < n`:

* `H1` — `n = 3`: a **single concrete comparison**, `P 4 ^ 3 < P 3 ^ 4`. Both sides are specific values of the sequence, so
  the claim is a finite check with no uniformity in `n`.
* `H2` — `3 < n`: the general range, where the inequality must hold for every admissible index and the growth of `P`
  relative to the exponents `n` and `n + 1` is what matters.

`n = 3` is the boundary of the admissible set — the one index a uniform-in-`n` argument need not cover. The conclusion is a
single inequality with no existential, so the glue is a plain `by_cases`.

Note the parent's **sibling** `H1` is a bridge (`(∀ n ≥ 3, …) → (∀ n ≥ 3, root form)`) and so was rejected rather than
reduced: a `P → Q` implication has no decomposition, since neither an antecedent to produce nor a conclusion to split is
available (round 596). `H2` is the parent's only decomposable hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a359930_R1`; its `open OMA.S_oeis_a359930` is
repeated below (round 621 — `P` is used unqualified); both branches nonempty (`n = 3` and `n = 4`) (round 506/620);
decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486); neither branch is
an identity (round 638).

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.

Selected using round 673's **multi-parameter filter** rather than the old "short statement" criterion.
-/

-- Reduction oeis-a359930.R1.H2.R1 of step oeis-a359930.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a359930_R1_H2_R1

open OMA.S_oeis_a359930

/-- The boundary index `n = 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n = 3 → P (n + 1) ^ n < P n ^ (n + 1)

/-- The general range `3 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≠ 3 → P (n + 1) ^ n < P n ^ (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a359930_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 3
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a359930_R1_H2_R1

import OMAReductions.R_oeis_a188861_R1
import Mathlib

/-!
# Step `oeis-a188861.R1.H2.R1`: split off the boundary index `n = 2`

`H2` of that reduction is a linear closed form for the sequence:

    ∀ n : ℕ, 2 ≤ n → a n = 27 * n - 13

The hypothesis `2 ≤ n` makes `n = 2` the smallest admissible index, so the split is by `n = 2` versus `2 < n`:

* `H1` — `n = 2`: the formula evaluates to `27 · 2 - 13 = 41`, so the claim is the single value identity `a 2 = 41`. Both
  sides are specific integers, so this is one finite check with no uniformity in `n`.
* `H2` — `2 < n`, so `n ≥ 3`: the general range, where the identity must hold for every admissible index — the substantive
  claim, and the one in which the linear growth of `a` is compared against `27 n - 13` throughout.

`n = 2` is the boundary of the admissible set, the one index a uniform-in-`n` argument need not cover. The conclusion is a
single equation with no existential, so the glue is a plain `by_cases`.

**Note on the truncated subtraction.** The expression `27 * n - 13` is `ℕ`-subtraction, so it would truncate for small `n`;
but the hypothesis `2 ≤ n` gives `27 n - 13 ≥ 41`, so truncation never occurs in the admissible range and the formula behaves
as ordinary integer subtraction throughout. Worth stating explicitly because the `n = 2` branch is the closest to the
truncation boundary, and checking that it stays clear is part of verifying the split is faithful.

**Round 696's check applied:** the conclusion predicate is the equality `a n = 27 * n - 13`. Neither branch has it as a
hypothesis (hypotheses are `2 ≤ n`, plus `n = 2` in `H1` — which does not by itself give `a 2 = 41`, since that still has to
be computed). So neither branch is `P → P`.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a188861_R1`; its `open OMA.S_oeis_a188861` is
repeated below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `2 ≤ n → a n = 27 * n - 13` (rounds 668–669), preserving the `ℕ`-subtraction.
-/

-- Reduction oeis-a188861.R1.H2.R1 of step oeis-a188861.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a188861_R1_H2_R1

open OMA.S_oeis_a188861

/-- The boundary index `n = 2`, where the formula gives `41`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n = 2 → a n = 27 * n - 13

/-- The general range `2 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 2 → a n = 27 * n - 13

theorem main : H1 → H2 → OMA.R_oeis_a188861_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a188861_R1_H2_R1

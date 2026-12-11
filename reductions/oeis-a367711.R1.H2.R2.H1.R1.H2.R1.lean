import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a367711…H1.R1.H2.R1`: split off the boundary index `n = 8`

`H2` of that reduction bounds the sum of prime factors of the sequence values:

    ∀ n : ℕ, 8 ≤ n → sopfr (a n) < n

The hypothesis `8 ≤ n` makes `n = 8` the smallest admissible index, so the split is by `n = 8` versus `8 < n`:

* `H1` — `n = 8`: the claim becomes the concrete inequality `sopfr (a 8) < 8` — a single arithmetic comparison, since `a 8`
  is a specific integer. No uniformity in `n` is required.
* `H2` — `8 < n`: the general range, where the bound must hold for every admissible `n` — the substantive claim, comparing the
  prime-factor sum of `a n` against the index itself.

`n = 8` is the boundary of the admissible set, the one index a uniform-in-`n` argument need not cover. The conclusion is a
single inequality with no existential, so the glue is a plain `by_cases`.

**Round 696's check applied:** the conclusion predicate is `sopfr (a n) < n`. Neither branch has it among its hypotheses
(they are `8 ≤ n`, plus `n = 8` in `H1`). In `H1` the hypothesis `n = 8` does not yield the inequality — it only makes the
two sides specific, after which `sopfr (a 8) < 8` must still be computed. So neither branch is `P → P`.

Both branches are nonempty (`n = 8` and `n = 9`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1`; its `open OMA.S_oeis_a367711`
is repeated below (round 621 — `sopfr` and `a` are used unqualified); both branches nonempty (round 506/620); decidable axis,
no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `8 ≤ n → sopfr (a n) < n` (rounds 668–669) — note the two functions compose as `sopfr (a n)`, which
must not be flattened.

**Note on a statement skipped without testing.** The sibling family `oeis-a393032.R1.H2` has the same construct as
`oeis-a393031.R1.H2`, which `oma.sh check` rejected at round 698 as unaddressable; the same construct in the same family group
was therefore skipped rather than tested again. That is an *inference*, not a measurement — and rounds 651–663 showed such
inferences have been wrong before (a `type_of%` parent was addressable at 663 after failing at 651), so it is recorded as a
judgement rather than a fact.
-/

-- Reduction oeis-a367711.R1.H2.R2.H1.R1.H2.R1 of step oeis-a367711.R1.H2.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a367711

/-- The boundary index `n = 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n = 8 → sopfr (a n) < n

/-- The general range `8 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≠ 8 → sopfr (a n) < n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 8
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H2_R1

import OMAReductions.R_oeis_a394752_R1
import Mathlib

/-!
# Step `oeis-a394752.R1.H2.R1`: split off the boundary index `n = 287`

`H2` of that reduction asserts non-vanishing of the sequence from index 287 onward:

    ∀ n : ℕ, 287 ≤ n → G n ≠ 0

The hypothesis `287 ≤ n` makes `n = 287` the smallest admissible index, so the split is by `n = 287` versus `287 < n`:

* `H1` — `n = 287`: the claim is the single non-vanishing assertion `G 287 ≠ 0` — one concrete arithmetic fact about a
  specific value.
* `H2` — `287 < n`: the general range, where non-vanishing must be argued for every admissible `n` — the substantive claim,
  and the one in which the recurrence or closed form governing `G` matters.

`n = 287` is the boundary of the admissible set, the one index a uniform-in-`n` argument need not cover. The conclusion is a
single disequality with no existential, so the glue is a plain `by_cases`.

**Round 696's check, with round 704's refinement:** the conclusion predicate is `G n ≠ 0`, i.e. `≠ 0` applied to `G n`. Neither
branch's hypotheses mention `G` at all (they are `287 ≤ n`, and `n = 287` in `H1`), so not only is the conclusion absent from the
hypotheses, the *function* it constrains is absent too. Neither branch is `P → P`.

Both branches are nonempty (`n = 287` and `n = 288`), so no empty branch; neither is an identity (round 638) — `G 287 ≠ 0` is a
fact about a specific value.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a394752_R1`; its `open OMA.S_oeis_a394752` is
repeated below (round 621 — `G` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `287 ≤ n → G n ≠ 0` (rounds 668–669). Note the hypothesis is `≤` while the split condition is `=`, and the
conclusion is a disequality — three different relations on three different expressions, so the numerals and relations were
reproduced with care.
-/

-- Reduction oeis-a394752.R1.H2.R1 of step oeis-a394752.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a394752_R1_H2_R1

open OMA.S_oeis_a394752

/-- The boundary index `n = 287`. -/
def H1 : Prop :=
  ∀ n : ℕ, 287 ≤ n → n = 287 → G n ≠ 0

/-- The general range `287 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 287 ≤ n → n ≠ 287 → G n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a394752_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 287
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a394752_R1_H2_R1

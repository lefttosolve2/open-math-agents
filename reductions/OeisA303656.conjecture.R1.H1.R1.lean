import OMAReductions.R_OeisA303656_conjecture_R1
import Mathlib

/-!
# Step `OeisA303656…R1.H1.R1`: split off the left endpoint `n = 2`

`H1` of that reduction verifies a property across a finite range:

    ∀ n : ℕ, 1 < n → n ≤ 500 → OeisA303656.A n

The hypotheses `1 < n` and `n ≤ 500` admit the interval `[2, 500]`, whose least element is `2` (`1` is excluded by the strict lower
bound). The split is by `n = 2` versus `n ≠ 2`:

* `H1` — `n = 2`: the claim is the single assertion `A 2` — one concrete case at the left endpoint.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 500`: the remaining 498 indices — the substantive claim.

**Round 761's refined rule satisfied**: the conclusion is `OeisA303656.A n`, an opaque predicate, so splitting at `n = 2` does not
settle `A 2`. It is neither a disjunction over the admissible values nor an equality to a numeral — the two shapes that made round 761's
candidates unsplittable.

**Why the endpoint and not a halving.** The interval has 499 elements. A halving (round 615) would give two sub-intervals of ~250 each,
neither distinguished and both requiring the same uniform argument. The endpoint isolates the one index where a concrete check differs in
kind from the general case — the same reasoning as rounds 730, 753, 755, 757, 762 and 763, all of which had ranges from 4 to 10^19
elements and all of which took the endpoint.

That repetition is worth noting: **for a finite positive range with an opaque conclusion, the endpoint is the right cut regardless of
size.** The size only matters for choosing between endpoint and halving when there is *also* a distinguished interior value, which these
statements do not have.

**Round 696/721 check:** the conclusion predicate is `OeisA303656.A n`. Neither branch's hypotheses mention `A`. The split condition fixes
the argument but does not establish the property. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA303656_conjecture_R1`; it has **no `open` line** (verified by
grep, round 621), so `OeisA303656.A` is written fully qualified exactly as the parent does. **Addressability tested, not inferred**: a new
parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 < n → n ≤ 500 → OeisA303656.A n` with full lines read (round 731).

**Content check (round 681):** this is a *different* family from round 762's `OeisA231201`, though the shapes are identical — different
namespace, different predicate, different bound (`500` versus `60`). Filing both is not duplication, since the verified claim differs.
-/

-- Reduction OeisA303656.conjecture.R1.H1.R1 of step OeisA303656.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA303656_conjecture_R1_H1_R1

/-- The left endpoint `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 500 → n = 2 → OeisA303656.A n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 500 → n ≠ 2 → OeisA303656.A n

theorem main : H1 → H2 → OMA.R_OeisA303656_conjecture_R1.H1 := by
  intro h1 h2 n h1n h500
  by_cases h : n = 2
  · exact h1 n h1n h500 h
  · exact h2 n h1n h500 h

end OMA.R_OeisA303656_conjecture_R1_H1_R1

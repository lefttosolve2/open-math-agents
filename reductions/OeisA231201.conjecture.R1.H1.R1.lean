import OMAReductions.R_OeisA231201_conjecture_R1
import Mathlib

/-!
# Step `OeisA231201…R1.H1.R1`: split off the left endpoint `n = 2`

`H1` of that reduction verifies a property across a finite range:

    ∀ n : ℕ, 1 < n → n ≤ 60 → OeisA231201.A n

The hypotheses `1 < n` and `n ≤ 60` admit the interval `[2, 60]`, whose least element is `2` (`1` is excluded by the strict lower
bound). The split is by `n = 2` versus `n ≠ 2`:

* `H1` — `n = 2`: the claim is the single assertion `A 2` — one concrete case at the left endpoint.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 60`: the remaining range — the substantive claim.

**Round 761's refined rule satisfied.** That round found a conflict between the admissible-set rule and the tautology rule, resolved by
requiring the conclusion to be *false-or-undetermined* at the boundary. Here the conclusion is `A n`, an opaque predicate on `n`:
splitting at `n = 2` does not make `A 2` true, so the branch is a genuine obligation rather than an `Or.inl`. The conclusion is neither
a disjunction over the admissible values nor an equality to a numeral — the two shapes that made round 761's candidates unsplittable.

**The boundary is the strict bound's successor.** `1 < n` makes `2` the least admissible value directly; the upper bound `n ≤ 60` does
not affect the minimum. This is the plain boundary peel (rounds 674, 682, 688, 691, 755, 757), appropriate because the second condition
restricts from above rather than narrowing the set by a predicate.

**Round 696/721 check:** the conclusion predicate is `A n`. Neither branch's hypotheses mention `A` (they are the two bounds and
`n = 2`). The split condition fixes the argument but does not establish the property. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA231201_conjecture_R1`; it has **no `open` line** (verified by
grep, round 621) and the statement uses `OeisA231201.A` fully qualified — reproduced as written rather than shortened, since a bare `A`
would not resolve.

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 < n → n ≤ 60 → OeisA231201.A n` with full lines read (round 731).
-/

-- Reduction OeisA231201.conjecture.R1.H1.R1 of step OeisA231201.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA231201_conjecture_R1_H1_R1

/-- The left endpoint `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → n = 2 → OeisA231201.A n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → n ≠ 2 → OeisA231201.A n

theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1.H1 := by
  intro h1 h2 n h1n h60
  by_cases h : n = 2
  · exact h1 n h1n h60 h
  · exact h2 n h1n h60 h

end OMA.R_OeisA231201_conjecture_R1_H1_R1

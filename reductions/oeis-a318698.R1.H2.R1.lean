import OMAReductions.R_oeis_a318698_R1
import Mathlib

/-!
# Step `oeis-a318698.R1.H2.R1`: split the bijection into injectivity and surjectivity

`H2` of that reduction is the sibling of its `H1` (reduced at round 799), asserting bijectivity of a **different** sequence value:

    Function.Bijective (a 1)

`Function.Bijective f` is defined as `Function.Injective f ∧ Function.Surjective f`, so the conclusion decomposes into:

* `H1` — `Function.Injective (a 1)`: distinct inputs give distinct outputs.
* `H2` — `Function.Surjective (a 1)`: every output value is attained.

Neither implies the other, and `main` is `intro h1 h2; exact ⟨h1, h2⟩`.

**Distinct from round 799, and the distinction is a single character.** That round split `Function.Bijective (a 0)`; this is
`Function.Bijective (a 1)`. Different index, hence different function, hence a genuinely different claim — both may be true or either may fail
independently. The content check (round 681) passes because the statement bodies differ, but it is the narrowest margin in the lane so far: one
numeral, and the smallest possible change to it.

That narrowness is worth recording, because it makes the copy discipline load-bearing in a way it usually is not. A file stating
`Bijective (a 0)` where the parent says `Bijective (a 1)` would compile, be true, and prove the wrong thing — and the only defence is reading
the index from the parent's line rather than carrying it over from the previously-reduced sibling.

**The pool has many such siblings.** `Bijective (a 0)` and `Bijective (a 1)` both appear as separate hypotheses of the same parent, and the
`a318698` family presumably has more. Each is a legitimate distinct target, so this family alone can supply several rounds — but each requires
the index to be re-read rather than assumed, which is the opposite of the usual "warm sibling" economy where carrying context forward is the
advantage.

**Round 727–729 / 761 / 778 / 798 rules:** not engaged — no existential, no disjunction, no parameter split; and with two components and two
hypotheses no grouping decision arises (unlike round 798's three-component `BijOn`).

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a318698_R1` with `open OMA.S_oeis_a318698`, repeated below
(round 621 — `a` unqualified). **Addressability needed no test**: round 799 established this parent is addressable via its `H1`, and round
748's per-parent rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Function.Bijective (a 1)` with full lines read
(round 731) — the parenthesisation and **the index `1`** were both taken from the parent's own line, not from round 799's file.
-/

-- Reduction oeis-a318698.R1.H2.R1 of step oeis-a318698.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a318698_R1_H2_R1

open OMA.S_oeis_a318698

/-- Injectivity of `a 1`. -/
def H1 : Prop :=
  Function.Injective (a 1)

/-- Surjectivity of `a 1`. -/
def H2 : Prop :=
  Function.Surjective (a 1)

theorem main : H1 → H2 → OMA.R_oeis_a318698_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a318698_R1_H2_R1

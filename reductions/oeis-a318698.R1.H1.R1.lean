import OMAReductions.R_oeis_a318698_R1
import Mathlib

/-!
# Step `oeis-a318698.R1.H1.R1`: split the bijection into injectivity and surjectivity

`H1` of that reduction asserts that a particular sequence value, viewed as a function, is a bijection:

    Function.Bijective (a 0)

`Function.Bijective f` is *defined* as

    Function.Injective f ∧ Function.Surjective f

so the conclusion decomposes into two independent claims:

* `H1` — `Function.Injective (a 0)`: distinct inputs give distinct outputs.
* `H2` — `Function.Surjective (a 0)`: every output value is attained.

Neither implies the other without the other, and `main` is `intro h1 h2; exact ⟨h1, h2⟩` — constructor application.

**A fourteenth split kind: a two-component definitional conjunction, split pointwise.** Round 798 established the kind with `Set.BijOn`
(three components on restricted domains); this is the simplest instance — `Function.Bijective` is a bare product of two predicates with no
domain restriction:

| definition | unfolds to | components | round |
|---|---|---|---|
| `Function.Bijective` | `Injective ∧ Surjective` | 2 | **799** |
| `Set.BijOn` | `MapsTo ∧ InjOn ∧ SurjOn` | 3 | 798 |

Because there are exactly two components and the file provides two hypotheses, no grouping decision arises — `main` is a direct `⟨h1, h2⟩`. So
this is the cleanest member of the kind, and the one where the definition's internal order matters least (a swapped constructor `⟨h2, h1⟩`
would fail to elaborate, unlike the three-component case where the grouping is a real choice).

**`a 0` is a function value, not a function application.** The argument is `a 0` — the index `0` applied to `a` — and the *result* is what
`Bijective` is asserted of. So `a` must be a function-valued sequence (`ℕ → ℕ → ?` or similar), and the parenthesisation `(a 0)` marks that the
bijection is of the value at index `0`, not of `a` itself. Writing `Function.Bijective a` would be a different (and likely non-elaborating)
statement.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a318698_R1` with `open OMA.S_oeis_a318698`, repeated below
(round 621 — `a` is used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Function.Bijective (a 0)` with full lines read
(round 731) — the parenthesisation `(a 0)` and the qualified `Function.Bijective` were both preserved.
-/

-- Reduction oeis-a318698.R1.H1.R1 of step oeis-a318698.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a318698_R1_H1_R1

open OMA.S_oeis_a318698

/-- Injectivity of `a 0`. -/
def H1 : Prop :=
  Function.Injective (a 0)

/-- Surjectivity of `a 0`. -/
def H2 : Prop :=
  Function.Surjective (a 0)

theorem main : H1 → H2 → OMA.R_oeis_a318698_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a318698_R1_H1_R1

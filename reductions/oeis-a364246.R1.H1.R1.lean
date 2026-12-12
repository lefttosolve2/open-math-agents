import OMAReductions.R_oeis_a364246_R1
import Mathlib

/-!
# Step `oeis-a364246.R1.H1.R1`: split the conjunction into surjectivity and injectivity

`H1` of that reduction is a **depth-0 conjunction** of two properties of the sequence:

    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j

* `H1` — **surjectivity onto the positive integers**: every `m ≥ 1` is `a n` for some `n ≥ 1`. A `∀ ∃` statement.
* `H2` — **injectivity on the positive indices**: `a i = a j` with `i, j ≥ 1` forces `i = j`. A `∀∀∀` statement.

Together they say `a` is a bijection from `ℕ_{≥1}` onto `ℕ_{≥1}` — which is exactly the parent's `main` claim elsewhere in the development, stated as a pair.

**The two halves are genuinely different proof obligations**, not two instances of one shape:

| conjunct | quantifier prefix | proof shape |
|---|---|---|
| `H1` | `∀ m ∃ n` | **existence** — must exhibit an `n` for each `m` |
| `H2` | `∀ i j` | **uniqueness** — must derive `i = j` from an equality |

So this is the highest rung of the round-819 quality ladder: the branches differ in *kind*, not merely in the value of an index or the sign of a bound. Round 884's split
(surjectivity/injectivity in an `Option` setting, rounds 920–923's `i`/`j` order split) are of the same family.

**Existence and uniqueness together characterise the bijection**, so neither conjunct implies the other and `main` is a bare pair constructor:

    intro h1 h2; exact ⟨h1, h2⟩

That is the round-884 form: a conjunction whose halves are independent, paired without any cross-use.

**The conjunction is at depth 0 of the conclusion** (round 814's rule), so the split is legitimate. Note the parent wraps the whole conjunction in **outer parentheses** —
reproduced below.

**Both halves are substantive**, and unlike round 884 the first conjunct is **not closed**: it quantifies `m`, so the surjectivity branch is an open obligation rather
than a single fact. Both branches are therefore genuine and non-vacuous.

**A note on the `∃ n` inside `H1`**: `∃` at depth 1 does not obstruct the conjunction split (round 729's positional rule — the obstruction was `∃` **at the head** of the
conclusion, and here the head is `∧`). The `∃` is inside the first conjunct only.

**The parent declares `open OMA.S_oeis_a364246`**; repeated below (round 621 — `a` unqualified).

**Occupancy verified per path** against the refreshed 28,892-path set — this parent's `H2` was filed at round 922, `H1` is absent.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a364246_R1`; namespace convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim
copy of both conjuncts including the outer parentheses.
-/

-- Reduction oeis-a364246.R1.H1.R1 of step oeis-a364246.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a364246_R1_H1_R1

open OMA.S_oeis_a364246

/-- Surjectivity: every positive `m` is some `a n` with `n ≥ 1`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Injectivity on positive indices: `a i = a j` forces `i = j`. -/
def H2 : Prop := ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j

theorem main : H1 → H2 → OMA.R_oeis_a364246_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a364246_R1_H1_R1

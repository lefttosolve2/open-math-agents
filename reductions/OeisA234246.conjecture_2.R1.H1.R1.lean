import OMAReductions.R_OeisA234246_conjecture_2_R1
import Mathlib

/-!
# Step `OeisA234246…conjecture_2.R1.H1.R1`: split off the least enumerated value `n = 4`

`H1` of that reduction verifies a value at each of nine enumerated indices:

    ∀ n : ℕ, n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) → OeisA234246.a n = 1

The hypothesis is **explicit membership** in a finite set, so — unlike an opaque predicate — the admissible set is known exactly and its least
element can be read off directly: **`4`**. The split is by `n = 4` versus `n ≠ 4`.

* `H1` — `n = 4`: the claim is the single equation `a 4 = 1`.
* `H2` — `n ∈ {5, 8, 9, 12, 13, 24, 33, 49}`: the remaining eight indices.

**An explicitly enumerated hypothesis is the easiest admissible-set computation possible.** Compare the range of difficulty in the lane:

| round | how the admissible set was determined | least element |
|---|---|---|
| 759 | intersect five conditions | 53 |
| 773 | scan forward for the next prime | 373 |
| 792 | subtract a fourteen-element exclusion from a range | 11 |
| **795** | **read off the enumeration directly** | **4** |

Here there is no computation at all: the hypothesis *is* the set, so `min` is immediate. This is the degenerate case of the round-684 rule, and
worth recording as such — the rule does not require work, it requires the admissible set to be *legible*, and an enumeration makes it
maximally so.

**The split is informative because the indices are structurally irregular.** `{4, 5, 8, 9, 12, 13, 24, 33, 49}` has no simple description — not
an arithmetic progression, not a residue class — so each membership genuinely requires its own verification. The `n = 4` branch isolates the
first of nine independent facts.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction; and the split does not settle `a 4 = 1` (the split
condition identifies the index, the equation must still be proved).

Both branches are nonempty (`n = 4` and `n = 5`), so no empty branch. The `H2` branch's hypothesis is `n ∈ {5, …}`, which is inhabited.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA234246_conjecture_2_R1` with **no `open` line** (verified by grep,
round 621), and the statement uses `OeisA234246.a` fully qualified — reproduced as written rather than shortened. The Finset literal carries an
explicit `: Finset ℕ` ascription, reproduced.

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the nine numerals
`4, 5, 8, 9, 12, 13, 24, 33, 49` were reproduced in order.
-/

-- Reduction OeisA234246.conjecture_2.R1.H1.R1 of step OeisA234246.conjecture_2.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA234246_conjecture_2_R1_H1_R1

/-- The least enumerated value `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) → n = 4 → OeisA234246.a n = 1

/-- The remaining eight enumerated values. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) → n ≠ 4 → OeisA234246.a n = 1

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_2_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 4
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_OeisA234246_conjecture_2_R1_H1_R1

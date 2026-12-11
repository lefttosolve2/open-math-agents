import OMAReductions.R_oeis_a248835_R1
import Mathlib

/-!
# Step `oeis-a248835.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction asserts a prime between `n` and `a n` for a bounded range:

    ∀ n : ℕ, 1 < n → n ≤ 500 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

The lower bound `1 < n` is **strict**, so the floor is `1` and the least admissible `n` is **`2`**. The upper bound `n ≤ 500` does not participate in the minimum (rounds
949/973).

| hypothesis | kind | effect on least element |
|---|---|---|
| `1 < n` | **lower**, strict | **sets the floor at `2`** |
| `n ≤ 500` | upper | none |

**The complement of round 936's `H2` in the same parent.** That hypothesis is `1 < n → 500 < n → ∃ p, …`, covering `(500, ∞)`; this covers `(1, 500]`. Together they partition
`n > 1`.

| | **`H1` (this round)** | `H2` (round 936) |
|---|---|---|
| range | `(1, 500]` | `(500, ∞)` |
| binding bound | `1 < n` | `500 < n` |
| least admissible | **`2`** | `501` |

So the pair is a **complementary partition with adjacent boundaries** (`500`/`501`) — the round-808/859 pattern, and the first such pair in this family.

> Note that both hypotheses share the redundant `1 < n`: in `H2` it is implied by `500 < n`, and it is reproduced there anyway (round 754/760's rule). Here it is the *binding*
> bound. So the same conjunct is redundant in one branch and decisive in the other — a property of the branch, not of the conjunct.

**Round 921's check passes by absence**: the conclusion `∃ p, p.Prime ∧ n < p ∧ p < a n` names no numeral outside the existential (round 962's membership-like class).

**The `∃ p` is untouched** — both branches retain it with only `n` restricted (round 936).

**`p.Prime ∧ n < p ∧ p < a n`** is the witness property — a three-fold conjunction. Note both comparisons involve `p`, one against `n` and one against `a n`, so the statement
says the prime lies strictly between.

**At `n = 2`** the branch asserts a prime strictly between `2` and `a 2`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a248835_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a248835.R1.H1.R1 of step oeis-a248835.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a248835_R1_H1_R1

open OMA.S_oeis_a248835

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 500 → n = 2 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 500 → n ≠ 2 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

theorem main : H1 → H2 → OMA.R_oeis_a248835_R1.H1 := by
  intro h1 h2 n h1n h500
  by_cases h : n = 2
  · exact h1 n h1n h500 h
  · exact h2 n h1n h500 h

end OMA.R_oeis_a248835_R1_H1_R1

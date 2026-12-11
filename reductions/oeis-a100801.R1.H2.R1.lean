import OMAReductions.R_oeis_a100801_R1
import Mathlib

/-!
# Step `oeis-a100801.R1.H2.R1`: split off the least admissible `n = 201`

`H2` of that reduction asserts that iterating a digit-sum step eventually returns a multiple of `n`:

    ∀ n : ℕ, 0 < n → 200 < n → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

**Two lower bounds on `n`, one redundant.** `200 < n` implies `0 < n`, so the first hypothesis is logically redundant and is reproduced anyway (rounds 754/760/936). The
tighter bound sets the floor:

| hypothesis | floor implied | binding? |
|---|---|---|
| `0 < n` | 1 | superseded |
| `200 < n` | **201** | **binding** |

So the least admissible `n` is **`201`**, and the split is by `n = 201` versus `n ≠ 201`.

**Second instance of the two-bounds-on-one-variable configuration** (round 936 was the first). Both are `(weak) → (strong) → (existential conclusion)` with the strong bound
strict, so the pair confirms the rule "the tightest bound sets the floor, the weaker contributes nothing" within the same shape.

**The `∃ k` is untouched by the split** — both branches retain `∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n`, with only `n` restricted. Round 936's finding, applied directly:
`∃` at the head blocks a structural split but not a parameter split.

**`digitSumStep^[k] n`** is function iteration, written with the `^[k]` notation — the `k`-fold iterate of `digitSumStep` applied to `n`. The brackets and the `^` must be
reproduced exactly: `digitSumStep^[k] n` is iteration, whereas `digitSumStep ^ k` would be exponentiation of a number and would not typecheck here, and `digitSumStep k n`
would be a two-argument application.

That is a notation hazard the lane has not seen before — `^[k]` versus `^ k` differ in one character and mean entirely different things.

**`0 < k`** inside the existential is the witness's own lower bound: the iterate count must be positive, so `k = 0` (the identity) is excluded. That is a filter on the
*witness*, not on `n`, so it does not affect the boundary.

**The conclusion's `∧`** is the witness property, inside the `∃` — not a conclusion-head conjunction (round 931's table).

**`open OMA.S_oeis_a100801`** repeated (round 621) — `digitSumStep` is unqualified.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a100801_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 28,944-path set. No `let`, no `∀ᶠ`; verbatim copy of the three-hypothesis chain.
-/

-- Reduction oeis-a100801.R1.H2.R1 of step oeis-a100801.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a100801_R1_H2_R1

open OMA.S_oeis_a100801

/-- The least admissible `n = 201` — set by the tighter of two bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 200 < n → n = 201 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

/-- The remaining range `n ≠ 201`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 200 < n → n ≠ 201 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

theorem main : H1 → H2 → OMA.R_oeis_a100801_R1.H2 := by
  intro h1 h2 n hn0 h200
  by_cases h : n = 201
  · exact h1 n hn0 h200 h
  · exact h2 n hn0 h200 h

end OMA.R_oeis_a100801_R1_H2_R1

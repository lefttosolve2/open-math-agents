import OMAReductions.R_oeis_a344845_R1
import Mathlib

/-!
# Step `oeis-a344845.R1.H2.R1`: split off the initial index `n = 1`

`H2` of that reduction is a squared comparison between two sequences:

    ∀ n : ℕ, 1 ≤ n → 3 * m n ^ 2 < 4 * a n ^ 2

Equivalently (dividing by the positive `a n ^ 2`) it says `(m n / a n) ^ 2 < 4/3`, i.e. `m n / a n < 2/√3 ≈ 1.1547` — a bound
on the **ratio** of the two sequences.

The split is by `n = 1` versus `1 < n`:

* `H1` — `n = 1`: a single numerical relation between the specific values `m 1` and `a 1`, i.e. `3 · m 1² < 4 · a 1²`.
  No uniformity in `n`, and no recurrence is consumed.
* `H2` — `1 < n`: every later index, where the ratio bound must be propagated by whatever recurrences define `m` and `a`.

**On the choice of axis.** The alternative — splitting where the ratio bound `2/√3` crosses an integer — is unavailable: the
threshold is irrational and constant, so there is no `n` at which the *character* of the bound changes. Round 682 split at
`n = 1` because the exponent there is an integer while it is fractional afterwards; that qualitative transition does not
exist here, so this is a case where the range boundary is genuinely the best available axis rather than a fallback taken
without thought. Recording the distinction so the two rounds' identical-looking split points are not mistaken for the same
reasoning.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch; neither is an identity (round 638) — `3 · m 1² < 4 · a 1²`
is a specific numerical claim.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a344845_R1`; its `open OMA.S_oeis_a344845` is
repeated below (round 621 — `m` and `a` are used unqualified); both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no existential constant (round 582/594); no `let` (round 486).

The parent's **sibling `H1` was rejected as a bridge** (`(∀ n ≥ 1, 3m² < 4a²) → (∀ n ≥ 1, √(3/4)·m < a)`) per round 596 — so
`H2` is the only decomposable hypothesis.

**Verbatim copy** (rounds 668–669); free-target check with content deduplication (round 681).
-/

-- Reduction oeis-a344845.R1.H2.R1 of step oeis-a344845.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a344845_R1_H2_R1

open OMA.S_oeis_a344845

/-- The initial index `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → 3 * m n ^ 2 < 4 * a n ^ 2

/-- The inductive step `1 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → 3 * m n ^ 2 < 4 * a n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a344845_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a344845_R1_H2_R1

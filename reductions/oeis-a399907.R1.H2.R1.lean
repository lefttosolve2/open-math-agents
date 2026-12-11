import OMAReductions.R_oeis_a399907_R1
import Mathlib

/-!
# Step `oeis-a399907.R1.H2.R1`: split off the boundary index `n = 4`

`H2` of that reduction is an exact difference identity between two OEIS sequences:

    ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = (A399908 n : ℤ) - 1

The hypothesis `4 ≤ n` makes `n = 4` the smallest admissible index, so the split is by `n = 4` versus `4 < n`:

* `H1` — `n = 4`: a **single concrete instance** of the identity, `a 4 = A399908 4 - 1`. Both values are specific integers,
  so the claim is one finite verification with no uniformity in `n`. It is also the seed: whatever recurrence generates `a`
  and `A399908`, the relation at `n = 4` is the initial check from which the general case is propagated.
* `H2` — `4 < n`: the general range, where the identity must hold for every admissible index — presumably by relating the
  two sequences' recurrences step by step from the base case.

`n = 4` is the boundary of the admissible set and, for term-recursive sequences, the base of the induction. The conclusion is
a single equation with no existential, so the glue is a plain `by_cases`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a399907_R1`; its `open OMA.S_oeis_a399907` is
repeated below (round 621 — both `a` and `A399908` are used unqualified); both branches nonempty (`n = 4` and `n = 5`)
(round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486);
neither branch is an identity in the round-638 sense — `a 4 = A399908 4 - 1` is a specific numerical claim.

The statement is copied **verbatim** including the `ℤ` casts on both sides (rounds 668–669).

**Free-target check with round 680's *content* correction:** this statement body was deduplicated against every other
candidate's body text, so it is confirmed not to repeat a statement already filed under a different sequence name — the check
round 680 found missing.
-/

-- Reduction oeis-a399907.R1.H2.R1 of step oeis-a399907.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a399907_R1_H2_R1

open OMA.S_oeis_a399907

/-- The boundary index `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n = 4 → (a n : ℤ) = (A399908 n : ℤ) - 1

/-- The general range `4 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 4 → (a n : ℤ) = (A399908 n : ℤ) - 1

theorem main : H1 → H2 → OMA.R_oeis_a399907_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 4
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a399907_R1_H2_R1

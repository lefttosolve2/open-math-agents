import OMAReductions.R_oeis_a281659_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a281659…H2.R1.H2.R1`: split the biconditional into its two directions

`H2` of that reduction characterises positivity of the sequence by an existential:

    ∀ n : ℕ, 0 < a n ↔ ∃ x y z w : ℕ, P n x y z w

The conclusion is a **biconditional** and splits into its two directions, each universally quantified over `n`:

* `H1` — `∀ n, 0 < a n → ∃ x y z w, P n x y z w`: the **forward** direction. Positivity of `a n` yields a witness quadruple. This is a
  *construction*: from a numeric fact about the sequence, exhibit `x, y, z, w` satisfying `P`.
* `H2` — `∀ n, (∃ x y z w, P n x y z w) → 0 < a n`: the **backward** direction. A witness quadruple implies positivity. This is a
  *consumption*: from an existential hypothesis, derive a numeric bound.

Neither implies the other, and `main` is `fun n => ⟨h1 n, h2 n⟩` — the pair constructor, with no `by_cases` and no witness choice.

**Why the existential causes no difficulty here.** `H1` must *produce* witnesses and `H2` *consumes* them, but each branch handles its own
existential independently: `H1`'s is in its conclusion, `H2`'s is in its hypothesis. Neither branch needs to share a witness with the other
(the round-509 trap), because the biconditional decomposition never asks `main` to relate the two sides.

**The round-727/729 positional rule is not engaged.** That rule concerns an existential lying *between a split variable and the
conclusion*. Here the decomposition is over the connective, so there is no split variable; `n` is universally quantified outside the
biconditional and both branches retain it.

**Round 761's check:** neither branch's conclusion is a disjunction, and no parameter value is being split — the tautology risk that round
identified requires a parameter split, which this is not.

Both directions are genuine obligations — one constructs witnesses, the other consumes them — so neither branch is empty in the round-506
sense.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a281659_R1_H2_R1`; its `open OMA.S_oeis_a281659` is repeated below
(round 621 — `a` and `P` are used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `0 < a n ↔ ∃ x y z w : ℕ, P n x y z w` with full
lines read (round 731) — note the existential binds **four** variables `x y z w` of type `ℕ` in one `∃`, and `P` takes all of `n, x, y,
z, w` as arguments; both the binding form and the arity were reproduced exactly.

**On the scan that found this.** Round 775 established that biconditionals are the cleanest split target, and noted that my earlier scans
had been *filtering them out* because they required a numeric parameter in the hypothesis chain. A dedicated scan for `↔` in the
conclusion returned **42** targets, of which this is the second taken. That is a pool the lane had been excluding by the shape of its own
instrument rather than by any property of the statements — the same failure mode as the over-broad `∃` filter corrected at round 728.
-/

-- Reduction oeis-a281659.R1.H2.R1.H2.R1 of step oeis-a281659.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a281659_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

/-- The forward direction: positivity yields a witness quadruple. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n → ∃ x y z w : ℕ, P n x y z w

/-- The backward direction: a witness quadruple yields positivity. -/
def H2 : Prop :=
  ∀ n : ℕ, (∃ x y z w : ℕ, P n x y z w) → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H2_R1.H2 := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a281659_R1_H2_R1_H2_R1

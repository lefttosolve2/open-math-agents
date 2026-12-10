import OMAReductions.R_oeis_a360519_R1
import Mathlib

/-!
# Step `oeis-a360519.R1.H1.R1`: split the biconditional into its two directions

`H1` of that reduction characterises the sequence's value set by a membership equivalence:

    ∀ m, InC m ↔ ∃ n, 1 ≤ n ∧ a n = m

The conclusion is a **biconditional**, and its two directions are independent claims:

* `H1` — `InC m → ∃ n, 1 ≤ n ∧ a n = m`: the **forward** direction. It says every member of `C` is attained by the sequence at a positive
  index — i.e. `C` is contained in the range of `a`.
* `H2` — `(∃ n, 1 ≤ n ∧ a n = m) → InC m`: the **backward** direction. It says every value attained at a positive index belongs to `C` —
  i.e. the range of `a` is contained in `C`.

Neither implies the other: the forward direction is a containment of `C` in the range, the backward is the reverse containment. Together
they are the equality of the two sets, and `main` becomes the pair constructor applied per `m`.

**Why this decomposition is the canonical one.** A biconditional `P ↔ Q` has exactly one structural decomposition that preserves content —
into `P → Q` and `Q → P`. Unlike splitting a disjunction (which requires the branches to *produce* a choice, round 761's obstacle) or an
existential (which requires shared witnesses, round 509), the two directions of a biconditional are simply both required, with no witness
sharing and no choice.

**The existential sits inside `H2`'s hypothesis and `H1`'s conclusion.** In `H1` it is in the conclusion (after no other hypothesis); in
`H2` it is a *hypothesis* to be consumed. Neither position is the round-727/729 trap, which concerns an existential between a split
variable and the conclusion — here there is no split variable at all, since the decomposition is over the connective rather than over a
parameter.

**Round 761's check:** neither branch's conclusion is a disjunction over admissible values, and the split is not on a parameter value at
all — so the tautology risk that round identified does not arise. `main`'s proof is `fun m => ⟨h1 m, h2 m⟩`, a constructor application.

**Round 727–729 positional rule:** not engaged; there is no parameter being split.

Both directions are genuine obligations (each asserts a containment), so neither branch is empty in the round-506 sense.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a360519_R1` with `open OMA.S_oeis_a360519`, repeated below (round 621 — `InC` and `a` are used unqualified).
**Addressability needed no test**: round 774 established this parent is addressable via its `H2`, and round 748's per-parent rule
classifies `H1` as well.

Decidable axis (a connective decomposition, not a `by_cases`); no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`;
verbatim copy of `InC m ↔ ∃ n, 1 ≤ n ∧ a n = m` with full lines read (round 731) — note the direction of the `↔` and the placement of
`1 ≤ n` **inside** the existential (conjunct, not quantifier guard); both were reproduced exactly.
-/

-- Reduction oeis-a360519.R1.H1.R1 of step oeis-a360519.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a360519_R1_H1_R1

open OMA.S_oeis_a360519

/-- The forward direction: every member of `C` is attained. -/
def H1 : Prop :=
  ∀ m, InC m → ∃ n, 1 ≤ n ∧ a n = m

/-- The backward direction: every attained value lies in `C`. -/
def H2 : Prop :=
  ∀ m, (∃ n, 1 ≤ n ∧ a n = m) → InC m

theorem main : H1 → H2 → OMA.R_oeis_a360519_R1.H1 := by
  intro h1 h2 m
  exact ⟨h1 m, h2 m⟩

end OMA.R_oeis_a360519_R1_H1_R1

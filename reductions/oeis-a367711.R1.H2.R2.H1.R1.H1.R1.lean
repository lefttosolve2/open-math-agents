import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a367711…H1.R1.H1.R1`: split off the left endpoint `n = 1`

`H1` of that reduction is a pointwise comparison over a seven-element range:

    ∀ n : ℕ, 1 ≤ n → n < 8 → n < a n

The hypotheses `1 ≤ n` and `n < 8` admit the interval `[1, 7]`, whose least element is `1`. The split is by `n = 1` versus `n ≠ 1`:

* `H1` — `n = 1`: the claim is the single inequality `1 < a 1` — one concrete comparison at the left endpoint.
* `H2` — `n ≠ 1`, so `2 ≤ n ≤ 7`: the remaining six indices — the substantive claim.

**The upper bound is strict, which makes it `7`.** `n < 8` admits `n ≤ 7`, so the range is `[1, 7]` and not `[1, 8]`. The minimum is
unaffected — `1 ≤ n` supplies it — but noting the strictness matters for the admissible set's extent, and it is the mirror of round 753's
observation that a strict lower bound shifts the minimum up by one.

**Round 761's refined rule satisfied**: the conclusion is `n < a n`, a comparison between `n` and a function value. Splitting at `n = 1`
gives `1 < a 1`, which is an evaluation of `a` at a point rather than something the split settles. It is neither a disjunction over the
admissible values nor an equality to a numeral.

**Round 696/721 check:** the conclusion predicate is `n < a n`. Neither branch's hypotheses mention `a` (they are the two bounds and
`n = 1`). The split fixes `n` but `1 < a 1` must still be established. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1`; its `open OMA.S_oeis_a367711` is
repeated below (round 621 — `a` is used unqualified). **Addressability tested, not inferred**: a deep node of a family I have not worked
(round 748's per-parent rule). Note this is a `R1` node nested four levels deep — depth has no bearing on addressability, which is
parent-local, but it does mean the fully qualified namespace must be reproduced exactly.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 ≤ n → n < 8 → n < a n` with full lines read (round 731) — the strict upper bound `n < 8` was reproduced rather than
rewritten as `n ≤ 7`, since rewriting would change the statement.

**On the withdrawn sibling this round.** `OeisA303656.conjecture.R1.H2.R1` was written and verified (ACCEPTED, 24 s) but the desk reported
`@John-A-McMahon` already has it waiting in #157200, filed earlier; the file was withdrawn and no PR was made (rounds 651–652's
procedure). Their split is presumably the same boundary peel, so this was a convergent collision (round 733's class), not an avoidable one.
-/

-- Reduction oeis-a367711.R1.H2.R2.H1.R1.H1.R1 of step oeis-a367711.R1.H2.R2.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H1_R1

open OMA.S_oeis_a367711

/-- The left endpoint `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 8 → n = 1 → n < a n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 8 → n ≠ 1 → n < a n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n h1n hlt
  by_cases h : n = 1
  · exact h1 n h1n hlt h
  · exact h2 n h1n hlt h

end OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H1_R1

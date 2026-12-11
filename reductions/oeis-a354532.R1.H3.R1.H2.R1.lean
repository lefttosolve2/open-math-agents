import OMAReductions.R_oeis_a354532_R1_H3_R1
import Mathlib

/-!
# Step `oeis-a354532…H3.R1.H2.R1`: split off the least admissible `k = 53`

`H2` of that reduction identifies the primes among a filtered set of integers:

    ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → 50 ≤ k → A354532 k → k.Prime

The hypotheses `Odd k`, `¬ 3 ∣ k`, `¬ 5 ∣ k` and `50 ≤ k` together admit the odd integers at least `50` that are divisible by neither
`3` nor `5`: `{51, 53, 59, 61, 67, …}` minus multiples — the least element is **`53`** (`51` is divisible by `3`, `51` and `53` are
both odd, and `50` is even). The split is by `k = 53` versus `k ≠ 53`.

* `H1` — `k = 53`: the claim is the single implication `A354532 53 → 53.Prime`, and `53` is in fact prime, so the branch's content is
  the concrete primality check at the first admissible value.
* `H2` — `k ≠ 53`: the remaining admissible integers, where the implication must be argued from the sequence condition `A354532 k`.

**The admissible-set computation is the substance of the choice.** With five hypotheses the least element is found by intersecting them
in order: `Odd k ∧ 50 ≤ k` gives `{51, 53, 55, …}`; `¬ 3 ∣ k` removes `51, 57, 63, …`; `¬ 5 ∣ k` removes `55, 65, …`; leaving `53`
as the least. The hypothesis `k ≠ 1` is **redundant** given `50 ≤ k` and is reproduced rather than dropped (round 754's rule).

That redundancy is worth noting: with five hypotheses, two of them (`k ≠ 1` and, in effect, the parity-plus-bound pair) overlap, and
the least element comes from the *interaction* of three conditions rather than any single one. This is the most constrained admissible
set the lane has computed — five conditions, four of them contributing to the boundary.

**Round 696/721 check:** the conclusion predicate is `k.Prime`. It appears in no branch's hypotheses; note `A354532 k` is an opaque
sequence condition that does not by itself imply primality — that is exactly the statement's content. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`k = 53` and `k = 59`, both admissible), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a354532_R1_H3_R1`; its `open OMA.S_oeis_a354532` is repeated
below (round 621 — `A354532` is used unqualified). **Addressability tested, not inferred**: the parent `R1` may or may not be
addressable, and this is the `H3.R1` node — a distinct parent — so a test is required (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of the full hypothesis chain with full lines read (round 731) — the five hypotheses appear in the order
`Odd`, `¬3∣`, `¬5∣`, `k ≠ 1`, `50 ≤`, and that order was preserved exactly.
-/

-- Reduction oeis-a354532.R1.H3.R1.H2.R1 of step oeis-a354532.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a354532_R1_H3_R1_H2_R1

open OMA.S_oeis_a354532

/-- The least admissible `k = 53`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → 50 ≤ k → k = 53 → A354532 k → k.Prime

/-- The remaining admissible `k ≠ 53`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → 50 ≤ k → k ≠ 53 → A354532 k → k.Prime

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1_H3_R1.H2 := by
  intro h1 h2 k hod h3 h5 h1ne h50
  by_cases h : k = 53
  · exact h1 k hod h3 h5 h1ne h50 h
  · exact h2 k hod h3 h5 h1ne h50 h

end OMA.R_oeis_a354532_R1_H3_R1_H2_R1

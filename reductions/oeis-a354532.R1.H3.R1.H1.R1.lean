import OMAReductions.R_oeis_a354532_R1_H3_R1
import Mathlib

/-!
# Step `oeis-a354532…H3.R1.H1.R1`: split off the least admissible `k = 7`

`H1` of that reduction is the **complement** of its sibling `H2` (reduced at round 759): the same four constraints but with `k < 50`
instead of `50 ≤ k`:

    ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → k < 50 → A354532 k → k.Prime

The admissible set is the odd integers below `50` divisible by neither `3` nor `5`, excluding `1`: `{7, 11, 13, 17, 19, 23, 29, 31,
37, 41, 43, 47, 49}`. The least element is **`7`**: `1` is excluded by `k ≠ 1`, `3` by `3 ∣ 3`, `5` by `5 ∣ 5`, and `7` is the first
odd integer satisfying all four conditions. The split is by `k = 7` versus `k ≠ 7`.

* `H1` — `k = 7`: the claim is the single implication `A354532 7 → 7.Prime`, and `7` is prime.
* `H2` — `k ≠ 7`: the remaining twelve admissible values below `50`.

**The two siblings partition the range.** Round 759's `H2` covers `50 ≤ k`; this covers `k < 50`. Together they cover every `k`, so
the pair decomposes the whole claim into a finite below-`50` verification and an unbounded tail. That is the same complement structure
as rounds 687/694 (Squarefree) and 685/695 (Lehmer directions), and here the two least elements (`7` and `53`) are far apart because the
two halves of the range are.

**The admissible-set computation differs between the siblings.** For `50 ≤ k` the first candidates were `51, 53, …` and the
divisibility conditions decided `53`. For `k < 50` the small candidates include `1, 3, 5` which the *explicit* conditions remove, so the
answer `7` depends on using every one of the four hypotheses — including the `k ≠ 1` that was **redundant** in the sibling. So the
redundancy is branch-specific: `k ≠ 1` matters below `50` and does not above it. That is a reason to reproduce redundant hypotheses
(round 754) rather than reason about them globally — the redundancy can be local to a range.

**Round 696/721 check:** the conclusion predicate is `k.Prime`; `A354532 k` is an opaque sequence condition that does not imply it.
No branch has the conclusion among its hypotheses. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`k = 7` and `k = 11`, both admissible), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a354532_R1_H3_R1`; its `open OMA.S_oeis_a354532` is repeated
below (round 621). **Addressability needed no test**: round 759 established this parent is addressable via its `H2`, and round 748's
per-parent rule classifies `H1` as well.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of the hypothesis chain with full lines read (round 731) — the only difference from round 759's statement is the bound
`k < 50` versus `50 ≤ k`, and that difference was reproduced exactly.
-/

-- Reduction oeis-a354532.R1.H3.R1.H1.R1 of step oeis-a354532.R1.H3.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a354532_R1_H3_R1_H1_R1

open OMA.S_oeis_a354532

/-- The least admissible `k = 7`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → k < 50 → k = 7 → A354532 k → k.Prime

/-- The remaining admissible `k ≠ 7` below 50. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → k < 50 → k ≠ 7 → A354532 k → k.Prime

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1_H3_R1.H1 := by
  intro h1 h2 k hod h3 h5 h1ne hlt
  by_cases h : k = 7
  · exact h1 k hod h3 h5 h1ne hlt h
  · exact h2 k hod h3 h5 h1ne hlt h

end OMA.R_oeis_a354532_R1_H3_R1_H1_R1

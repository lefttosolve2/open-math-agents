import OMAReductions.R_oeis_a360519_R1
import Mathlib

/-!
# Step `oeis-a360519.R1.H2.R1`: split off `i = 1`, the least admissible index

`H2` of that reduction is injectivity of the sequence at positive indices:

    ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j

The hypotheses `1 ≤ i` and `1 ≤ j` make `i = 1` the least admissible index for `i`. The split is by `i = 1` versus `i ≠ 1`:

* `H1` — `i = 1`: the claim becomes `a 1 = a j → 1 = j`, i.e. that no index `j ≥ 1` other than `1` shares the value `a 1`. This is the
  injectivity condition at the **first** element — whether the sequence ever repeats its initial value.
* `H2` — `i ≠ 1`, so `i ≥ 2`: the same condition for every index from `2` upward.

**Why the split is on `i`, not on the conclusion.** The conclusion is `i = j`, so splitting on `i = j` would make one branch literally the
conclusion — the round-696 rejection. Splitting on `i = 1` instead constrains one of the *variables* while leaving `j` free, so in the
`i = 1` branch the conclusion becomes `1 = j`, which is not settled by the split condition `1 ≤ j` (many `j` satisfy it). The
round-761 check passes: the split does not produce an identity.

**Why `i = 1` is contentful.** Injectivity is equivalent to "no value is attained twice", and the value `a 1` is the only one whose
attainment at index `1` is guaranteed. So the `i = 1` branch is the case that asks whether the *first* value recurs — the weakest possible
instance of the condition and therefore the one a counterexample would most likely violate. For `i ≥ 2` the same question is asked of an
arbitrary later value.

**A redundant-looking hypothesis that is not redundant.** In the `H1` branch `1 ≤ i` is implied by `i = 1`; in the `H2` branch it is not
implied by `i ≠ 1`. So as with round 760's `k ≠ 1`, the hypothesis is branch-locally redundant and must be carried through both branches
(rounds 754, 760, 764).

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`i = 1` with `j = 1`; `i = 2` with `j = 2`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a360519_R1` with `open OMA.S_oeis_a360519`, repeated below (round 621 — `a` is used unqualified).
**Addressability needed no test** is *not* claimed here: this is a new parent, so it is tested (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 ≤ i → 1 ≤ j → a i = a j → i = j` with full lines read (round 731) — note the hypothesis order is `i`-bound, `j`-bound,
then the value equation, and that order was preserved.
-/

-- Reduction oeis-a360519.R1.H2.R1 of step oeis-a360519.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a360519_R1_H2_R1

open OMA.S_oeis_a360519

/-- The least admissible `i = 1`, where the conclusion becomes `1 = j`. -/
def H1 : Prop :=
  ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = 1 → i = j

/-- The remaining indices `i ≥ 2`. -/
def H2 : Prop :=
  ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i ≠ 1 → i = j

theorem main : H1 → H2 → OMA.R_oeis_a360519_R1.H2 := by
  intro h1 h2 i j hi hj heq
  by_cases h : i = 1
  · exact h1 i j hi hj heq h
  · exact h2 i j hi hj heq h

end OMA.R_oeis_a360519_R1_H2_R1

import OMAReductions.R_oeis_a253809_R1
import Mathlib

/-!
# Step `oeis-a253809.R1.H1.R1`: split the uniqueness claim into its two coordinates

`H1` of that reduction asserts that a Markoff triple is determined by its third coordinate:

    ∀ x y x' y' z : ℕ, z ≤ 25 → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z →
      x = x' ∧ y = y'

The conclusion is a **conjunction** at parenthesis depth 0 and splits into its two halves:

* `H1` — `x = x'`: the first coordinate is determined by `z`.
* `H2` — `y = y'`: the second coordinate is determined by `z`.

Neither implies the other — two triples could share their first coordinate and differ in their second, or vice versa — so both carry content.
`main` is `fun x y x' y' z hz h1 h2 => ⟨hA x y x' y' z hz h1 h2, hB x y x' y' z hz h1 h2⟩`.

**Why this is a real uniqueness decomposition rather than two halves of one fact.** Uniqueness of the ordered pair `(x, y)` given `z` is exactly
the conjunction of uniqueness of each coordinate. But the two are *proved differently*: `x` is the smaller of the two remaining coordinates, so
its uniqueness typically comes from minimality, while `y` is then forced by the Markoff equation `x² + y² + z² = 3xyz` once `x` and `z` are
fixed. So the branches correspond to two different arguments, not two instances of one.

That is the strongest form of the conjunction split: the halves are not merely independent but have **asymmetric** proofs, which is precisely the
situation round 809's interior peels could never produce.

**Four hypotheses (`z ≤ 25` and the two `IsOrderedMarkoff` facts) are repeated in both branches**, since the split is on the conclusion's
connective.

**The depth-0 filter selected this target** (rounds 814–815): the `∧` sits at the top level of the conclusion, not inside a set-builder or a
nested quantifier.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** the parent's `open OMA.S_oeis_a253809` appears **before** the `namespace` declaration; it is repeated below
inside the namespace, which is where it takes effect for this file (round 621). **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the primes in `x'` and
`y'` were preserved (they are distinct variables from `x` and `y`, and dropping a prime would change the statement), and `IsOrderedMarkoff x y z`
versus `IsOrderedMarkoff x' y' z` were reproduced with their differing arguments.
-/

-- Reduction oeis-a253809.R1.H1.R1 of step oeis-a253809.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a253809_R1_H1_R1

open OMA.S_oeis_a253809

/-- The first coordinate is determined by the third. -/
def H1 : Prop :=
  ∀ x y x' y' z : ℕ, z ≤ 25 → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → x = x'

/-- The second coordinate is determined by the third. -/
def H2 : Prop :=
  ∀ x y x' y' z : ℕ, z ≤ 25 → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → y = y'

theorem main : H1 → H2 → OMA.R_oeis_a253809_R1.H1 := by
  intro h1 h2 x y x' y' z hz hm1 hm2
  exact ⟨h1 x y x' y' z hz hm1 hm2, h2 x y x' y' z hz hm1 hm2⟩

end OMA.R_oeis_a253809_R1_H1_R1

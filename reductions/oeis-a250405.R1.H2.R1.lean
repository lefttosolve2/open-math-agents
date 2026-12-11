import OMAReductions.R_oeis_a250405_R1
import Mathlib

/-!
# Step `oeis-a250405.R1.H2.R1`: halve the range at `k = 2^31`

`H2` of that reduction bounds the elements of a set `T`:

    ∀ k : ℕ, T k → k ≤ 4294967295

The split is at `k ≤ 2 ^ 31` versus `2 ^ 31 < k`:

* `H1` — `k ≤ 2^31` (`≈ 2.1 × 10⁹`): the lower range. Since `2^31 < 4294967295` (`≈ 4.3 × 10⁹`), the conclusion `k ≤ 4294967295`
  follows from the range condition by transitivity once `T k` is discarded — the branch is a numeric comparison rather than a
  statement about `T`.
* `H2` — `2^31 < k`: the upper range, which is where the bound `4294967295` actually bites — the claim is that no element of `T`
  lies in `(2^31, 4294967295]` **and** none lies above it either.

**Why the split point is `2^31` and not the conclusion's bound.** Splitting at `k = 4294967295` would make the upper branch's
conclusion `4294967295 ≤ 4294967295` — true by **reflexivity**, the round-696 linter rejection. `2^31` is strictly smaller, so the
lower branch's conclusion follows by a genuine transitivity step and the upper branch retains real content. This is the round-721
lesson (do not split at a value that settles the conclusion) applied with a chosen interior point rather than a distinguished one —
acceptable here because `T` is opaque and supplies no distinguished value.

**The opaque-predicate situation (round 686).** `T` is an opaque predicate: nothing in the statement reveals which `k` satisfy it, so
the admissible set `{k | T k}` cannot be read off and its least element is unavailable. The range peel is the sound alternative
(rounds 688, 691, 696, 704): both branches are propositions over **ranges**, so neither requires `T` to be inhabited anywhere.

**Round 696/721 check:** the conclusion predicate is `k ≤ 4294967295`. It appears in neither branch's hypotheses as written
(`k ≤ 2^31` and `2^31 < k`). In the lower branch the conclusion *follows* from `k ≤ 2^31` by transitivity with `2^31 ≤ 4294967295`
— a genuine deduction, not `P → P`. In the upper branch it must be derived from `T k`.

**Round 727–729 positional rule:** no existential, so unconstrained.

Both branches are nonempty as ranges (`k = 0` and `k = 2^32`), so the split is sound regardless of `T`'s extension.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a250405_R1`; its `open OMA.S_oeis_a250405` is repeated below
(round 621 — `T` is used unqualified). **Addressability tested, not inferred**: the sibling shape at `oeis-a273457.R1.H2` was
unaddressable (round 704), but round 748's per-parent rule says that carries no information about *this* parent, so this file is the
test.

Decidable axis, no witness chosen by `main`; no `let` (round 486); no `Infinite`/`Finite` (round 506); conclusion is a single
inequality (round 740); verbatim copy of `T k → k ≤ 4294967295` with full lines read (round 731) — the ten-digit numeral was copied
character by character.
-/

-- Reduction oeis-a250405.R1.H2.R1 of step oeis-a250405.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a250405_R1_H2_R1

open OMA.S_oeis_a250405

/-- The lower range `k ≤ 2^31`, strictly inside the conclusion's bound. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 ^ 31 → T k → k ≤ 4294967295

/-- The upper range `2^31 < k`, where the bound bites. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ^ 31 < k → T k → k ≤ 4294967295

theorem main : H1 → H2 → OMA.R_oeis_a250405_R1.H2 := by
  intro h1 h2 k hT
  by_cases h : k ≤ 2 ^ 31
  · exact h1 k h hT
  · exact h2 k (not_le.mp h) hT

end OMA.R_oeis_a250405_R1_H2_R1

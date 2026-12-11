import OMAReductions.R_oeis_a110673_R1
import Mathlib

/-!
# Step `oeis-a110673.R1.H1.R1`: halve the range at `n = 250`

`H1` of that reduction asserts that every term of a set up to `500` is odd:

    ∀ n : ℕ, n ≤ 500 → IsTerm n → Odd n

The split is at `n ≤ 250` versus `250 < n`:

* `H1` — `n ≤ 250`: the lower half of the range.
* `H2` — `250 < n`, so together with `n ≤ 500` the upper half `(250, 500]`.

**Why a halving rather than an endpoint.** `IsTerm` is an **opaque predicate** (round 686): nothing in the statement reveals which `n`
satisfy it, so the admissible set `{n | n ≤ 500 ∧ IsTerm n}` cannot be read off and has no computable least element. The range peel is
the sound alternative (rounds 688, 691, 696, 704, 752), and with a bound of `500` the midpoint `250` is the natural cut — unlike the
opaque-predicate cases at rounds 752 and 765, whose bounds were small or single-ended.

**Neither branch is reflexive or tautological.** The split condition constrains `n` to a *half-range*, not to a specific value, so neither
branch settles `Odd n`. This is the round-761 check: the conclusion is not a disjunction over admissible values, and the split does not
produce an equality to a numeral. The conclusion `Odd n` is a parity predicate that must be derived from `IsTerm n` in both branches.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty as ranges (`n = 0` and `n = 251`), so the split is sound regardless of `IsTerm`'s extension — and if `IsTerm`
has no terms above `250`, that branch's premise is unsatisfiable, which round 747 established is acceptable (a provable fact, not an empty
*given the split condition*).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a110673_R1`; its `open OMA.S_oeis_a110673` is repeated below
(round 621 — `IsTerm` is used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `n ≤ 500 → IsTerm n → Odd n` with full lines read (round 731) — note the hypothesis order is bound-then-predicate, and
that order was preserved.
-/

-- Reduction oeis-a110673.R1.H1.R1 of step oeis-a110673.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a110673_R1_H1_R1

open OMA.S_oeis_a110673

/-- The lower half `n ≤ 250`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → n ≤ 500 → IsTerm n → Odd n

/-- The upper half `250 < n`, still within `n ≤ 500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 500 → IsTerm n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a110673_R1.H1 := by
  intro h1 h2 n h500 hT
  by_cases h : n ≤ 250
  · exact h1 n h h500 hT
  · exact h2 n (not_le.mp h) h500 hT

end OMA.R_oeis_a110673_R1_H1_R1

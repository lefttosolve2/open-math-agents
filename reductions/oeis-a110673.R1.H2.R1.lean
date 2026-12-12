import OMAReductions.R_oeis_a110673_R1
import Mathlib

/-!
# Step `oeis-a110673.R1.H2.R1`: peel the unbounded tail at `n = 1000`

`H2` of that reduction asserts that every term above `500` is odd:

    ∀ n : ℕ, 500 < n → IsTerm n → Odd n

The split is at `n ≤ 1000` versus `1000 < n`, cutting the tail `(500, ∞)` into `(500, 1000]` and `(1000, ∞)`:

* `H1` — `500 < n ∧ n ≤ 1000`: the finite portion of the tail.
* `H2` — `1000 < n`: the far tail.

**Why an interior cut rather than an endpoint at `501`.** `IsTerm` is opaque (round 686), so `501` is not distinguished: there is no
reason to expect the predicate's extension to begin there, and no hand check that would be meaningful at it. An endpoint peel at `501`
would be a boundary of the *hypothesis* rather than of the mathematics. Cutting at `1000` instead makes the first branch a **finite**
range — which is what an algorithmic verification could discharge — and leaves the second branch as the genuinely unbounded claim.

That is the constructive version of round 768's criterion: for an opaque predicate with an unbounded tail, the useful cut is the one that
makes one branch *finite*, not the one that sits at the hypothesis's own boundary.

**Neither branch is reflexive**: both constrain `n` to a range, so `Odd n` is never settled by the split condition (round 761's check
passing structurally).

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty as ranges (`n = 501` and `n = 1001`), so the split is sound regardless of `IsTerm`'s extension; an unsatisfiable
premise in either (if the predicate has no terms there) is acceptable per round 747.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a110673_R1`; its `open OMA.S_oeis_a110673` is repeated below
(round 621 — `IsTerm` unqualified). **Addressability needed no test**: round 768 established this parent is addressable via its `H1`, and
round 748's per-parent rule classifies `H2` as well.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `500 < n → IsTerm n → Odd n` with full lines read (round 731) — the strict bound `500 < n` was reproduced as written
rather than rewritten as `501 ≤ n`.
-/

-- Reduction oeis-a110673.R1.H2.R1 of step oeis-a110673.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a110673_R1_H2_R1

open OMA.S_oeis_a110673

/-- The finite portion of the tail, `(500, 1000]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 1000 → IsTerm n → Odd n

/-- The far tail, `(1000, ∞)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → IsTerm n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a110673_R1.H2 := by
  intro h1 h2 n h500 hT
  by_cases h : n ≤ 1000
  · exact h1 n h500 h hT
  · exact h2 n (not_le.mp h) hT

end OMA.R_oeis_a110673_R1_H2_R1

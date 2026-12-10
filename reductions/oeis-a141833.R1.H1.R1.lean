import OMAReductions.R_oeis_a141833_R1
import Mathlib

/-!
# Step `oeis-a141833.R1.H1.R1`: split the two-sided bound into its halves

`H1` of that reduction sandwiches `zar` in a finite range:

    ∀ n : ℕ, 2 ≤ n → n ≤ 200 → 2 ≤ zar n ∧ zar n ≤ 5

The conclusion is a **conjunction** of two independent bounds on the same quantity, and splits into them:

* `H1` — `2 ≤ zar n`: the **lower** bound. The value is at least `2`.
* `H2` — `zar n ≤ 5`: the **upper** bound. The value is at most `5`.

Neither implies the other — a quantity can be large without being small, and vice versa — so both carry content. `main` is
`fun n hn h200 => ⟨h1 n hn h200, h2 n hn h200⟩`, a constructor application.

**A twelfth split kind, and the same structural class as `↔`, `∃!` and `=`.** Both conjuncts must be established, neither gives the other, and
`main` is trivial glue. The difference from those three is that here the two halves are *symmetric in kind* — both are bounds on `zar n` —
whereas a set equality's halves differ (a bound and a set of evaluations) and a biconditional's halves are opposite implications. So this is the
simplest member of the class: two independent assertions about one term.

**Why splitting is informative.** The two bounds would normally be proved by different arguments — a lower bound from a definition or a
counting argument, an upper bound from an estimate. So the branches correspond to genuinely separate proof obligations rather than two view of
one.

**Both range hypotheses are repeated in both branches** (rounds 754, 760, 782, 785, 786). Dropping `n ≤ 200` from either would make `main`
unprovable.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no parameter split, no disjunction.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a141833_R1` with `open OMA.S_oeis_a141833`, repeated below
(round 621 — `zar` is used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `2 ≤ n → n ≤ 200 → 2 ≤ zar n ∧ zar n ≤ 5` with full
lines read (round 731) — note the two bounds are written `2 ≤ zar n` and `zar n ≤ 5`, i.e. with `zar n` in **different positions**, and that
asymmetry was preserved.

**Post-`send` verification (round 788's rule).** After this round's `send`, the PR is confirmed via
`gh pr list --author thread3d --state open` filtered on this file's path — the only reliable check, since both the batch-empty signal and the
job log proved unreliable at round 788.
-/

-- Reduction oeis-a141833.R1.H1.R1 of step oeis-a141833.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a141833_R1_H1_R1

open OMA.S_oeis_a141833

/-- The lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 200 → 2 ≤ zar n

/-- The upper bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 200 → zar n ≤ 5

theorem main : H1 → H2 → OMA.R_oeis_a141833_R1.H1 := by
  intro h1 h2 n hn h200
  exact ⟨h1 n hn h200, h2 n hn h200⟩

end OMA.R_oeis_a141833_R1_H1_R1

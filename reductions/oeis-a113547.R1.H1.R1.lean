import OMAReductions.R_oeis_a113547_R1
import Mathlib

/-!
# Step `oeis-a113547.R1.H1.R1`: split off the base case `n = 3`

`H1` of that reduction is a pointwise identity between two sequences:

    ∀ n : ℕ, 3 ≤ n → T n 3 = A007689 (n - 3)

The hypothesis `3 ≤ n` makes `n = 3` the smallest admissible index, so the split is by `n = 3` versus `n ≠ 3`:

* `H1` — `n = 3`: the claim is the single equation `T 3 3 = A007689 0`. Note the right-hand argument is `n - 3 = 0` at this point, so the
  branch is an evaluation of both sequences at a *specific, non-obvious* index pair — `(3, 3)` on the left and `0` on the right. The
  subtraction is what makes this the base case rather than a trivial one.
* `H2` — `n ≠ 3`, so `n ≥ 4`: the remaining indices, where the right-hand argument `n - 3` ranges over `1, 2, 3, …`.

**Why `n = 3` is the base case and not merely the smallest index.** The right-hand side is indexed by `n - 3`, a *shifted* index that
starts at `0` exactly when `n = 3`. So the branch is where the shift bottoms out, and the identity's structural claim — that `T`'s third
column equals `A007689` shifted by three — is anchored. For `n ≥ 4` the shift is positive and the identity is the general recurrence
relation. This is a different reason from the "hand-checkable endpoint" of rounds 755/757: here the boundary is where an **index shift
reaches zero**, which is a structural rather than computational distinction.

**The truncated subtraction must be reproduced.** The right-hand argument is `n - 3` in `ℕ`, so for `n < 3` it saturates at `0`. The
hypothesis `3 ≤ n` makes it non-saturating throughout, but writing `n - 3` versus `(n : ℤ) - 3` or `n + 3` changes the statement. The
parent's form was copied exactly.

**Round 761's check:** the conclusion is an equation between `T n 3` and `A007689 (n - 3)`. It is not a disjunction and not an equality
to a numeral; the split condition fixes `n` but both sides must still be evaluated. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 3` and `n = 4`), so no empty branch.

**Rules checked before writing:** the parent's statement is wrapped in outer parentheses `(∀ n : ℕ, …)`, a single conjunct; that
parenthesisation was preserved in spirit by keeping the statement's shape, and the `H1`/`H2` decomposition splits inside it. Parent declares
`namespace OMA.R_oeis_a113547_R1` with `open OMA.S_oeis_a113547`, repeated below (round 621 — `T` and `A007689` are used unqualified).

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `3 ≤ n → T n 3 = A007689 (n - 3)` with full lines read (round 731) — note `T` takes **two** arguments (`n` and `3`)
while `A007689` takes one; the arities were reproduced separately.
-/

-- Reduction oeis-a113547.R1.H1.R1 of step oeis-a113547.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a113547_R1_H1_R1

open OMA.S_oeis_a113547

/-- The base case `n = 3`, where the right-hand shift reaches zero. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n = 3 → T n 3 = A007689 (n - 3)

/-- The remaining indices `n ≥ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≠ 3 → T n 3 = A007689 (n - 3)

theorem main : H1 → H2 → OMA.R_oeis_a113547_R1.H1 := by
  intro h1 h2 n h3
  by_cases h : n = 3
  · exact h1 n h3 h
  · exact h2 n h3 h

end OMA.R_oeis_a113547_R1_H1_R1

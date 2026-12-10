import OMAReductions.R_oeis_a061358_R1
import Mathlib

/-!
# Step `oeis-a061358.R1.H1.R1`: split off the left endpoint `n = 2`

`H1` of that reduction is a positivity claim over a finite index range:

    ∀ n : ℕ, 1 < n → n ≤ 300 → 0 < a (2 * n)

The hypotheses `1 < n` and `n ≤ 300` admit the interval `[2, 300]`, whose least element is `2`. The split is by `n = 2` versus
`n ≠ 2`:

* `H1` — `n = 2`: the claim is the single inequality `0 < a 4` — one concrete evaluation, at the left endpoint.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 300`: the remaining 298 indices — the substantive claim.

**The argument is `2 * n`, not `n`.** The conclusion evaluates `a` at `2 * n`, so the split at `n = 2` probes the sequence at argument `4`.
That does not affect the validity of the split — the axis is still `n`'s range — but it means the branch's concrete claim is about `a 4`,
and recording that correctly requires reproducing the `2 * n` argument rather than writing `a n`. This is the same class as round 763's
composition and round 770's `Odd (a n)`: a subterm that is easy to drop while the statement still compiles.

**Why the endpoint rather than a halving.** 299 indices; a halving (round 615) would give two sub-intervals of ~150, neither distinguished.
The endpoint isolates the smallest `n`, which is also the smallest argument `2 * n = 4` at which the sequence is probed — and for a
positivity claim the smallest argument is where a hand check is most meaningful.

**Round 761's check:** the conclusion is `0 < a (2 * n)`, an opaque positivity assertion — not a disjunction, not an equality to a
numeral. The split condition fixes `n` but leaves `0 < a 4` to be established. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a061358_R1`; its `open OMA.S_oeis_a061358` is repeated below
(round 621 — `a` is used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 < n → n ≤ 300 → 0 < a (2 * n)` with full lines read (round 731).
-/

-- Reduction oeis-a061358.R1.H1.R1 of step oeis-a061358.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a061358_R1_H1_R1

open OMA.S_oeis_a061358

/-- The left endpoint `n = 2`, probing the sequence at `a 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n = 2 → 0 < a (2 * n)

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n ≠ 2 → 0 < a (2 * n)

theorem main : H1 → H2 → OMA.R_oeis_a061358_R1.H1 := by
  intro h1 h2 n h1n h300
  by_cases h : n = 2
  · exact h1 n h1n h300 h
  · exact h2 n h1n h300 h

end OMA.R_oeis_a061358_R1_H1_R1

import OMAReductions.R_oeis_a074063_R1
import Mathlib

/-!
# Step `oeis-a074063.R1.H1.R1`: split off the least admissible `n = 58`

`H1` of that reduction verifies an existence property across a finite range:

    ∀ n : ℕ, 58 ≤ n → n ≤ 200 → OMA.S_oeis_a074063.Exists n

The hypotheses `58 ≤ n` and `n ≤ 200` bound `n` two-sidedly, so the admissible set is the interval `[58, 200]` and its least element is **`58`**. The
split is by `n = 58` versus `n ≠ 58`.

**Both bounds are non-strict, and they are written ascending** — `58 ≤ n` first, `n ≤ 200` second. The benign orientation of the round-753/758/828
order trap; checked rather than assumed, since several recent targets had the upper bound first.

**Neither bound is redundant** (round 829's check): `58 ≤ n` alone leaves the set unbounded above, making the "least admissible" the only distinguished
value but leaving the other branch infinite; `n ≤ 200` alone puts the minimum at `0`. Together they give a finite interval whose least element is `58`.
Here, unlike round 829's cardinality case, the interval being finite matters differently — it means both branches are finite ranges.

**The conclusion names a qualified predicate `OMA.S_oeis_a074063.Exists n`.** The parent carries **no `open` line** (verified by grep, round 621), so
the fully-qualified form is what the statement uses and what is reproduced. `Exists` is also a Lean identifier (`Exists` is the `∃` constructor), so
qualifying it is not merely stylistic — an unqualified `Exists` would resolve to the `Prop` former rather than this namespace's predicate, and the
statement would fail to typecheck rather than silently change. Worth noting as a case where the qualification is load-bearing.

**Round 825/833's conclusion test**: the conclusion is an opaque predicate applied to `n` — no parity, no bound usable as an axis, and not the axis
itself. No axis blocked, none suggested; the parameter split is the only option.

Both branches are nonempty (`n = 58` and `n = 59`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a074063_R1` and has **no `open` line** — so no open is repeated, and the
statement's qualified name is used as written (round 621's rule in its "nothing to repeat" form). **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the two-hypothesis chain.
-/

-- Reduction oeis-a074063.R1.H1.R1 of step oeis-a074063.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a074063_R1_H1_R1

/-- The least admissible `n = 58`. -/
def H1 : Prop :=
  ∀ n : ℕ, 58 ≤ n → n ≤ 200 → n = 58 → OMA.S_oeis_a074063.Exists n

/-- The remaining range `n ≠ 58`. -/
def H2 : Prop :=
  ∀ n : ℕ, 58 ≤ n → n ≤ 200 → n ≠ 58 → OMA.S_oeis_a074063.Exists n

theorem main : H1 → H2 → OMA.R_oeis_a074063_R1.H1 := by
  intro h1 h2 n h58 h200
  by_cases h : n = 58
  · exact h1 n h58 h200 h
  · exact h2 n h58 h200 h

end OMA.R_oeis_a074063_R1_H1_R1
